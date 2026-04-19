/*
  Signal Walk
  Copyright (C) 2026 Bernhard Schelling

  This software is provided 'as-is', without any express or implied
  warranty.  In no event will the authors be held liable for any damages
  arising from the use of this software.

  Permission is granted to anyone to use this software for any purpose,
  including commercial applications, and to alter it and redistribute it
  freely, subject to the following restrictions:

  1. The origin of this software must not be misrepresented; you must not
     claim that you wrote the original software. If you use this software
     in a product, an acknowledgment in the product documentation would be
     appreciated but is not required.
  2. Altered source versions must be plainly marked as such, and must not be
     misrepresented as being the original software.
  3. This notice may not be removed or altered from any source distribution.
*/

#include <ZL_Application.h>
#include <ZL_Display.h>
#include <ZL_Display3D.h>
#include <ZL_Surface.h>
#include <ZL_Signal.h>
#include <ZL_Audio.h>
#include <ZL_Font.h>
#include <ZL_Scene.h>
#include <ZL_Input.h>
#include <ZL_SynthImc.h>

enum { RIGHT = 1, DOWN = 2, LEFT = 4, UP = 8, ALLDIRS = 15, MAXSZ = 100, flag_lock = 0x1, flag_lit = 0x2, };
enum EPiece : char
{
	node_solo, // single connection
	node_straight, // straight line, two connections
	node_corner, // corner piece, two connections
	node_t, // T piece, three connections
	node_count,
};

static ZL_Font Font;
static ZL_Mesh MeshTile, MeshSource, MeshLight, MeshNode;
static ZL_Material MatOff[node_count], MatOn[node_count], MatLoop[node_count], MatHighligh, MatGlow, MatLock;
extern ZL_SynthImcTrack imcLit, imcMusic;
extern ZL_Sound sndTurn, sndTurn2, sndWin, sndStart;

static int w, h, wh, source, level;
static char conns[MAXSZ*MAXSZ], oks[MAXSZ*MAXSZ+1], oldoks[MAXSZ*MAXSZ], flags[MAXSZ*MAXSZ];
static float okdelay[MAXSZ*MAXSZ];
static ZL_Quat QuatTile[MAXSZ*MAXSZ], QuatTileDest[MAXSZ*MAXSZ];

static ZL_RenderList RenderList;
static ZL_Camera Camera;
static ZL_Light Light;
static ticks_t StartTick, CompleteTick, LeaveTick, ClickTick;
static int LitNote;

struct SNode { EPiece piece; char rot; } nodes[] = {
	/*0               */ { node_solo, 0 },
	/*RIGHT           */ { node_solo, 0 },
	/*DOWN            */ { node_solo, 1 },
	/*DOWN|RIGHT      */ { node_corner, 1 },
	/*LEFT            */ { node_solo, 2 },
	/*LEFT|RIGHT      */ { node_straight, 0 },
	/*LEFT|DOWN       */ { node_corner, 2 },
	/*LEFT|DOWN|RIGHT */ { node_t, 2 },
	/*UP              */ { node_solo, 3 },
	/*UP|RIGHT        */ { node_corner, 0 },
	/*UP|DOWN         */ { node_straight, 3 },
	/*UP|DOWN|RIGHT   */ { node_t, 1 },
	/*UP|LEFT         */ { node_corner, 3 },
	/*UP|LEFT|RIGHT   */ { node_t, 0 },
	/*UP|LEFT|DOWN    */ { node_t, 3 },
};

struct SLevels { int w, h; const char *msg1, *msg2; } Levels[] =
{
	{ 2, 2, "Click a piece to rotate it",  "Light up all signal lamps!" },
	{ 3, 3, "Use right-click to rotate counterclockwise",  "Light up all signal lamps!" },
	{ 5, 3, "Use middle-click to lock a piece" },
	{ 5, 5, "Have fun!" },
	{ 7, 5, "TIP: Start from the outside" },
	{ 7, 7, },
	{ 9, 7, },
	{ 9, 9, },
	{ 11, 9, "Thank you for playing!", "(The game will continue with random levels)" },
	{ 11, 11, },
};

static int SignalWalkValidate(int i, int dir = 0, int dist = 0, int* ploopi = NULL)
{
	if (!dir) { memcpy(oldoks, oks, wh); memset(oks, 0, wh+1); }
	int c = conns[i], rev = (dir ? ((dir > DOWN) ? (dir >> 2) : (dir << 2)) : 0);
	if (dir && (c & rev) == 0) return 0; // not connected
	if (oks[i])
	{
		oks[i] = 2;
		oks[wh] = true;
		if (ploopi && *ploopi == -1) *ploopi = i;
		return 0; // loop remains
	}
	if (!oks[i])
	{
		if (!oldoks[i]) okdelay[i] = (dist+1)*0.2f/w;
		oks[i] = true;
	}
	dist = (oldoks[i] ? 0 : dist + 1);
	int loopi = -1;
	int ret = 1 // return number of connections
		+ (((c & RIGHT) && (rev != RIGHT) && (i%w < (w-1))) ? SignalWalkValidate(i+1, RIGHT, dist, &loopi) : 0)
		+ (((c & DOWN ) && (rev != DOWN ) && (i/w < (h-1))) ? SignalWalkValidate(i+w, DOWN,  dist, &loopi) : 0)
		+ (((c & LEFT ) && (rev != LEFT ) && (i%w > (0  ))) ? SignalWalkValidate(i-1, LEFT,  dist, &loopi) : 0)
		+ (((c & UP   ) && (rev != UP   ) && (i/w > (0  ))) ? SignalWalkValidate(i-w, UP,    dist, &loopi) : 0);
	if (loopi != -1)
	{
		oks[i] = 2;
		if (ploopi && loopi != i) *ploopi = loopi;
	}
	return ret;
}

static void SignalWalkBuild(int newlevel)
{
	level = newlevel;
	SLevels& lvl = Levels[ZL_Math::Min(level - 1, (int)(COUNT_OF(Levels)-1))];
	w = lvl.w;
	h = lvl.h;
	wh = w*h;
	redo:

	// fill out fully connected grid
	for (int i = 0; i != wh; i++)
	{
		int x = (i%w), y = (i/w);
		conns[i] = (x > 0 ? LEFT : 0) | (x < w-1 ? RIGHT : 0) | (y > 0 ? UP : 0) | (y < h-1 ? DOWN : 0);
		oks[i] = false;
	}
	oks[w*h] = false;
	bool success = false;

	// for all non-border nodes with connections in all 4 directions, remove 1 random connection
	for (int a = 0; a != wh; a++)
	{
		if (conns[a] == ALLDIRS)
		{
			int dir = 1 << RAND_INT_RANGE(0, 3);
			int b = a + (dir == RIGHT ? 1 : (dir == DOWN ? w : (dir == LEFT ? -1 : -w)));
			conns[a] ^= dir;
			conns[b] ^= ((dir > DOWN) ? (dir >> 2) : (dir << 2)); // disconnect
		}
	}

	// cut random connections until the grid is still valid and has no circular loops
	for (int random_cut = 0; random_cut != wh*10; random_cut++)
	{
		int a = RAND_INT_RANGE(0, h-1) * w + RAND_INT_RANGE(0, w-1), dir = 1 << RAND_INT_RANGE(0, 3);
		if (dir == RIGHT && (a%w == (w-1))) continue;
		if (dir == DOWN  && (a/w == (h-1))) continue;
		if (dir == LEFT  && (a%w == (0  ))) continue;
		if (dir == UP    && (a/w == (0  ))) continue;
		if (!(conns[a] & dir) || (conns[a] == dir)) continue; // still connected and not the only remaining connection
		int b = a + (dir == RIGHT ? 1 : (dir == DOWN ? w : (dir == LEFT ? -1 : -w)));
		conns[a] ^= dir;
		conns[b] ^=((dir > DOWN) ? (dir >> 2) : (dir << 2)); // disconnect
		if (SignalWalkValidate(0) != wh)
		{
			conns[a] ^= dir;
			conns[b] ^=((dir > DOWN) ? (dir >> 2) : (dir << 2)); // grid became invalid, reconnect
		}
		else if (!oks[wh]) // no circular loops
		{
			success = true;
			break;
		}
	}

	// if we were very unlucky and failed to get a valid grid, retry up to 10 times
	if (!success)
		goto redo;

	// rotate all nodes randomly
	for (int i = 0; i != wh; i++)
	{
		int c = conns[i] << RAND_INT_RANGE(0,3);
		conns[i] = (c & ALLDIRS) | ((c & ~ALLDIRS) >> 4);
	}

	// find a random node with 2 or more connections to be our starting point
	source = RAND_INT_MAX(wh-1);
	while (nodes[conns[source]].piece == node_solo)
	{
		source = RAND_INT_MAX(wh-1);
	}

	// make sure no solo nodes are connected at the start
	recheck:
	SignalWalkValidate(source);
	for (int i = 0; i != wh; i++)
	{
		if (!oks[i] || nodes[conns[i]].piece != node_solo) continue;
		int c = conns[i] << (1 + RAND_INT_RANGE(0,1) * 2);
		conns[i] = (c & ALLDIRS) | ((c & ~ALLDIRS) >> 4);
		goto recheck;
	}

	memset(oks, 0, wh+1);
	oks[source] = true;
	SignalWalkValidate(source);
	okdelay[source] = -1;
	memset(flags, 0, wh);


	for (int i = 0; i != wh; i++)
	{
		int x = (i%w), y = (i/w);
		QuatTile[i] = QuatTileDest[i] = ZL_Quat::FromRotateZ(nodes[conns[i]].rot * PIHALF);;
	}

	StartTick = CompleteTick = LeaveTick = ClickTick = 0;
	LitNote = 0;
}

static void SignalWalkTurn(int i, bool right)
{
	int c = (conns[i] << (right ? 3 : 1));
	conns[i] = (c & ALLDIRS) | ((c & ~ALLDIRS) >> 4);
	QuatTileDest[i] *= ZL_Quat::FromRotateZ(PIHALF*(right?-1:1));

	bool done = SignalWalkValidate(source) == wh; // update conns
	(right ? sndTurn2 : sndTurn).Play();
}

static void Init()
{
	Font = ZL_Font("Data/MonkirtaPursuitNC.ttf.zip", 64);
	ZL_Surface srf_node_solo    = ZL_Surface("Data/node_solo.png"); // single connection
	ZL_Surface srf_node_straight= ZL_Surface("Data/node_straight.png"); // straight line, two connections
	ZL_Surface srf_node_corner  = ZL_Surface("Data/node_corner.png"); // corner piece, two connections
	ZL_Surface srf_node_t       = ZL_Surface("Data/node_t.png"); // T piece, three connections

	using namespace ZL_MaterialModes;
	MatLock = ZL_Material(MM_STATICCOLOR).SetUniformVec4(Z3U_COLOR, ZLRGBX(0x4E616E));
	MeshTile     = ZL_Mesh::FromPLY("Data/tile.zip", ZL_Material(MM_STATICCOLOR).SetUniformVec4(Z3U_COLOR, ZLRGBX(0x136AA8)));
	MeshLight    = ZL_Mesh::FromPLY("Data/light.zip", ZL_Material(MM_VERTEXCOLOR));
	MeshSource   = ZL_Mesh::FromPLY("Data/source.zip", ZL_Material(MM_VERTEXCOLOR));
	ZL_Material matOnOff = ZL_Material(MM_DIFFUSEMAP|MO_TRANSPARENCY|MM_STATICCOLOR);
	MatOff[node_solo    ]   = matOnOff.MakeNewMaterialInstance().SetDiffuseTexture(srf_node_solo    ).SetUniformVec4(Z3U_COLOR, ZL_Color::Gray);
	MatOff[node_straight]   = matOnOff.MakeNewMaterialInstance().SetDiffuseTexture(srf_node_straight).SetUniformVec4(Z3U_COLOR, ZL_Color::Gray);
	MatOff[node_corner  ]   = matOnOff.MakeNewMaterialInstance().SetDiffuseTexture(srf_node_corner  ).SetUniformVec4(Z3U_COLOR, ZL_Color::Gray);
	MatOff[node_t       ]   = matOnOff.MakeNewMaterialInstance().SetDiffuseTexture(srf_node_t       ).SetUniformVec4(Z3U_COLOR, ZL_Color::Gray);
	MatOn[node_solo    ]    = matOnOff.MakeNewMaterialInstance().SetDiffuseTexture(srf_node_solo    ).SetUniformVec4(Z3U_COLOR, ZL_Color::Yellow);
	MatOn[node_straight]    = matOnOff.MakeNewMaterialInstance().SetDiffuseTexture(srf_node_straight).SetUniformVec4(Z3U_COLOR, ZL_Color::Yellow);
	MatOn[node_corner  ]    = matOnOff.MakeNewMaterialInstance().SetDiffuseTexture(srf_node_corner  ).SetUniformVec4(Z3U_COLOR, ZL_Color::Yellow);
	MatOn[node_t       ]    = matOnOff.MakeNewMaterialInstance().SetDiffuseTexture(srf_node_t       ).SetUniformVec4(Z3U_COLOR, ZL_Color::Yellow);
	MatLoop[node_solo    ]  = matOnOff.MakeNewMaterialInstance().SetDiffuseTexture(srf_node_solo    ).SetUniformVec4(Z3U_COLOR, ZL_Color::Red);
	MatLoop[node_straight]  = matOnOff.MakeNewMaterialInstance().SetDiffuseTexture(srf_node_straight).SetUniformVec4(Z3U_COLOR, ZL_Color::Red);
	MatLoop[node_corner  ]  = matOnOff.MakeNewMaterialInstance().SetDiffuseTexture(srf_node_corner  ).SetUniformVec4(Z3U_COLOR, ZL_Color::Red);
	MatLoop[node_t       ]  = matOnOff.MakeNewMaterialInstance().SetDiffuseTexture(srf_node_t       ).SetUniformVec4(Z3U_COLOR, ZL_Color::Red);
	MeshNode = ZL_Mesh::BuildPlane(ZLV(.5,.5));

	MatHighligh = ZL_Material(MM_STATICCOLOR|MO_TRANSPARENCY).SetUniformVec4(Z3U_COLOR, ZLLUMA(1, 0.4));
	MatGlow = ZL_Material(MM_DIFFUSEMAP|MO_TRANSPARENCY|MO_ADDITIVE|MM_STATICCOLOR).MakeNewMaterialInstance().SetDiffuseTexture(ZL_Surface("Data/glow.png")).SetUniformVec4(Z3U_COLOR, ZLRGBA(1,1,0,.5));
}

static void DrawTextBordered(const ZL_Vector& p, const char* txt, scalar scale = 1, const ZL_Color& colfill = ZLWHITE, const ZL_Color& colborder = ZLBLACK, int border = 2, ZL_Origin::Type origin = ZL_Origin::Center)
{
	for (int i = 0; i < 9; i++) if (i != 4) Font.Draw(p.x+(border*((i%3)-1)), p.y+8+(border*((i/3)-1)), txt, scale, scale, colborder, origin);
	Font.Draw(p.x  , p.y+8  , txt, scale, scale, colfill, origin);
}

static void Draw()
{
	Light.SetDirectionalLight(5);
	Light.SetSpotLight(90);
	Light.SetColor(ZLRGB(.8,.8,.8));
	Camera.SetAmbientLightColor(ZLRGB(.4,.4,.4));

	RenderList.Reset();

	if (level == 0)
	{
		if (ZL_Input::Down(ZLK_ESCAPE)) ZL_Application::Quit();
		if (ZL_Input::Clicked(ZL_BUTTON_LEFT)) { SignalWalkBuild(1); sndStart.Play(); }

		Light.SetLookAt(ZL_Vector3(ZL_Vector::FromAngle(PIHALF*.5f) * 15, 15), ZLV3(0,0,0));
		Camera.SetLookAt( ZLV3(0, 1.3f, 1.1f), ZLV3(0,0,0));

		ZL_Matrix mtx = ZL_Matrix::MakeRotateTranslateScale(ZL_Quat::FromRotateZ(ZLSECONDS), ZLV3(0, 0, -.2f), ZLV3(1,1,1));
		RenderList.Add(MeshTile, mtx);
		RenderList.Add(MeshSource, mtx);
		ZL_Display::FillGradient(0, 0, ZLWIDTH, ZLHEIGHT, ZLRGB(0,.3,.3), ZLRGB(.3,0,.3), ZLRGB(.4,.4,.4), ZLRGB(.0,.4,.4));
		ZL_Display3D::DrawListWithLight(RenderList, Camera, Light);
		DrawTextBordered(ZLV(ZLHALFW, ZLFROMH(70)), "Welcome to", .8f, ZLLUMA(1, 1), ZLLUMA(0, 1));
		DrawTextBordered(ZLV(ZLHALFW, ZLFROMH(150)), "SIGNAL WALK", 2, ZLHSV(smod(ZLSECONDS*.1f, 1.0f), 1, 1), ZLLUMA(0, 1), 4);
		DrawTextBordered(ZLV(ZLHALFW,140), "Click the Mouse to Start", 0.6f);
		DrawTextBordered(ZLV(ZLHALFW,80), "[Alt+Enter] Toggle Fullscreen", 0.4f);
		DrawTextBordered(ZLV(18, 12), "(C) 2026 Bernhard Schelling", s(.5), ZLLUM(.5), ZLBLACK, 2, ZL_Origin::BottomLeft);
		return;
	}

	ZL_Vector3 ctr = ZLV(-.5+w*.5f, -.25f+h*.5f);
	Light.SetLookAt(ZL_Vector3(ZL_Vector::FromAngle(PIHALF*.5f) * 15, 15), ctr);
	Camera.SetLookAt(ctr + ZLV3(0, h*.3, h), ctr + ZLV3(0,0,0));

	#if defined(ZILLALOG)
	if (ZL_Input::Down(ZLK_1)) SignalWalkBuild(1);
	if (ZL_Input::Down(ZLK_2)) SignalWalkBuild(2);
	if (ZL_Input::Down(ZLK_3)) SignalWalkBuild(3);
	if (ZL_Input::Down(ZLK_4)) SignalWalkBuild(4);
	if (ZL_Input::Down(ZLK_5)) SignalWalkBuild(5);
	if (ZL_Input::Down(ZLK_6)) SignalWalkBuild(6);
	if (ZL_Input::Down(ZLK_7)) SignalWalkBuild(7);
	if (ZL_Input::Down(ZLK_8)) SignalWalkBuild(8);
	if (ZL_Input::Down(ZLK_9)) SignalWalkBuild(9);
	if (ZL_Input::Down(ZLK_0)) SignalWalkBuild(10);
	#endif

	float fIn = 0;
	if (!StartTick) StartTick = ZLTICKS;
	float secondsSinceStart = ZLSINCESECONDS(StartTick);
	if (secondsSinceStart < 1)
	{
		fIn = ZL_Easing::InQuint(ZL_Math::Clamp01(1.0f - secondsSinceStart));
	}
	if (LeaveTick && ZLSINCESECONDS(LeaveTick) > .3f)
	{
		fIn = ZL_Easing::InQuint(ZLSINCESECONDS(LeaveTick) - .3f);
	}
	ZL_SeededRand rndIn(LeaveTick ? LeaveTick : StartTick);

	ZL_Vector3 mouseRayStart, mouseRayEnd;
	Camera.ScreenToWorld(ZL_Input::Pointer(), &mouseRayStart, &mouseRayEnd);
	ZL_Vector mouseHover = ZL_Vector3::Lerp(mouseRayStart, mouseRayEnd, ZL_Math::Map(0, mouseRayStart.z, mouseRayEnd.z, 0, 1)).ToXY();
	int mouse_x = (int)(mouseHover.x+.4999f), mouse_y = (int)(mouseHover.y+.4999f);

	int okCount = 0, notOkCount = 0;
	for (int i = 0; i != wh; i++)
	{
		int x = (i%w), y = (i/w);
		if (mouse_x == x && mouse_y == y && !CompleteTick && fIn <= 0.05f)
		{
			if (fIn <= 0.001f) RenderList.Add(MeshNode, ZL_Matrix::MakeTranslateScale(ZLV3(mouse_x,mouse_y, 0), ZLV3(.8,.8,1)), MatHighligh);
			if (ZL_Input::Clicked(ZL_BUTTON_MIDDLE)) { flags[i] ^= flag_lock; if (!ClickTick) ClickTick = ZLTICKS; }
			if (!(flags[i] & flag_lock) && ZL_Input::Clicked(ZL_BUTTON_LEFT)) { SignalWalkTurn(i, false); if (!ClickTick) ClickTick = ZLTICKS; }
			if (!(flags[i] & flag_lock) && ZL_Input::Clicked(ZL_BUTTON_RIGHT)) { SignalWalkTurn(i, true); if (!ClickTick) ClickTick = ZLTICKS; }
		}

		float olddelay = okdelay[i];
		okdelay[i] -= ZLELAPSED;
		bool isok = (oks[i] && okdelay[i] < 0);
		bool wasok = (isok && olddelay < 0);

		QuatTile[i].SLerp(QuatTileDest[i], 0.5f);
		ZL_Matrix mtx = ZL_Matrix::MakeRotateTranslateScale(QuatTile[i], ZLV3(x, y, 0), ZLV3(1,1,1));

		if (fIn != 0.0f)
		{
			float f = fIn * (6.f + 80.f * rndIn.Factor());
			mtx.TranslateBy((Camera.GetDirection()+ZLV3(0,1,0))*-f);
			mtx.RotateBy(ZL_Quat::FromRotateZ(CompleteTick ? -f : f));
		}

		RenderList.Add(MeshNode, mtx, (isok ? (oks[i] == 2 ? MatLoop : MatOn) : MatOff)[nodes[conns[i]].piece]);
		mtx.TranslateBy(0, 0, -0.505f);
		RenderList.Add(MeshTile, mtx, ((flags[i] & flag_lock) ? MatLock : MeshTile.GetMaterial()));

		if (i == source)
		{
			mtx.TranslateBy(0, 0, 0.05f);
			RenderList.Add(MeshSource, mtx);
		}
		else if (nodes[conns[i]].piece == node_solo)
		{
			RenderList.Add(MeshLight, mtx);
			if (isok)
			{
				if (!wasok)
				{
					int note = 60 +
						((LitNote / 7) * 12) +
							((LitNote % 7) == 0 ? 0 :
							((LitNote % 7) == 1 ? 2 :
							((LitNote % 7) == 2 ? 4 :
							((LitNote % 7) == 3 ? 5 :
							((LitNote % 7) == 4 ? 7 :
							((LitNote % 7) == 5 ? 9 :
							((LitNote % 7) == 6 ? 11 : 0)))))));
					imcLit.NoteOff(0);
					imcLit.NoteOn(0, note);
					flags[i] |= flag_lit;
					LitNote++;
				}
				float t = -okdelay[i];
				mtx.TranslateBy(0, 0, 0.55f);
				mtx.SetScale(ZL_Easing::OutBounce(ZL_Math::Clamp01(t*2)*.8f));
				mtx.SetRotate(ZL_Quat::FromRotateZ(t));
				RenderList.Add(MeshNode, mtx, MatGlow);
				mtx.TranslateBy(0, 0, 0.05f);
				mtx.SetScale(ZL_Easing::OutBounce(ZL_Math::Clamp01(t*2))*.78f);
				mtx.SetRotate(ZL_Quat::FromRotateZ(t*-.8f));
				RenderList.Add(MeshNode, mtx, MatGlow);
			}
			else if (flags[i] & flag_lit)
			{
				flags[i] &= ~flag_lit;
				LitNote--;
			}
			
			(isok ? okCount : notOkCount)++;
		}
	}

	ZL_Display::FillGradient(0, 0, ZLWIDTH, ZLHEIGHT, ZLRGB(0,0,.3), ZLRGB(0,0,.3), ZLRGB(.0,.4,.4), ZLRGB(.0,.4,.4));
	ZL_Display3D::DrawListWithLight(RenderList, Camera, Light);

	if (!notOkCount && !CompleteTick && secondsSinceStart > 1.0f) { CompleteTick = ZLTICKS; }
	if (notOkCount && CompleteTick) CompleteTick = 0; // there was a bug where this happened...

	if (CompleteTick)
	{
		float a = (ZLSINCESECONDS(CompleteTick) < 1.0f ? ZLSINCESECONDS(CompleteTick) : (LeaveTick ? ZL_Math::Clamp01(1.0f - ZLSINCESECONDS(LeaveTick)) : 1.0f));
		DrawTextBordered(ZLCENTER + ZLV(0,50), "Complete!", 1, ZLLUMA(1, a), ZLLUMA(0, a));
		DrawTextBordered(ZLCENTER - ZLV(0,50), "Click to continue!", 1, ZLLUMA(1, a), ZLLUMA(0, a));
		if (!LeaveTick && ZL_Input::Clicked(ZL_BUTTON_LEFT) && ZLSINCESECONDS(CompleteTick) > 0.5f)
			{ LeaveTick = ZLTICKS; sndWin.Play();  }
		else if (LeaveTick && ZLSINCESECONDS(LeaveTick) > 1.1f)
			{ SignalWalkBuild(level + 1); }
	}
	else if (secondsSinceStart > 0.5f && (!ClickTick || ZLSINCESECONDS(ClickTick) < 1.0f))
	{
		float a = (ClickTick ? (1.0f - ZLSINCESECONDS(ClickTick)) : (secondsSinceStart < 1.5f ? (secondsSinceStart - 0.5f) : 1.0f));
		SLevels& lvl = Levels[ZL_Math::Min(level - 1, (int)(COUNT_OF(Levels)-1))];
		if (lvl.msg1) DrawTextBordered(ZLCENTER + ZLV(0,50), lvl.msg1, 1, ZLLUMA(1, a), ZLLUMA(0, a));
		if (lvl.msg2) DrawTextBordered(ZLCENTER - ZLV(0,50), lvl.msg2, 1, ZLLUMA(1, a), ZLLUMA(0, a));
	}

	DrawTextBordered(ZLV(10, ZLFROMH(45)), ZL_String::format("Level: %d", level).c_str(), .75f, ZLWHITE, ZLBLACK, 2, ZL_Origin::TopLeft);
	DrawTextBordered(ZLV(ZLFROMW(10), ZLFROMH(45)), ZL_String::format("Connected: %d / %d", okCount, okCount+notOkCount).c_str(), .75f, ZLWHITE, ZLBLACK, 2, ZL_Origin::TopRight);

	static float exithold;
	if (ZL_Input::Held(ZLK_ESCAPE))
	{
		exithold += ZLELAPSED;
		DrawTextBordered(ZLV(ZLHALFW,100), "Hold Escape to Exit", 1, ZL_Color::Red, ZLBLACK, 4);
		if (exithold > 2.0) level = 0;
	}
	else exithold = 0;
}

static struct sSignalWalk : public ZL_Application
{
	sSignalWalk() : ZL_Application(60) { }

	virtual void Load(int argc, char *argv[])
	{
		if (!ZL_Application::LoadReleaseDesktopDataBundle()) return;
		if (!ZL_Display::Init("Signal Walk", 1280, 720, ZL_DISPLAY_ALLOWRESIZEHORIZONTAL | ZL_DISPLAY_DEPTHBUFFER)) return;
		ZL_Display::ClearFill(ZL_Color::White);
		ZL_Display::SetAA(true);
		ZL_Audio::Init();
		ZL_Input::Init();
		ZL_Display3D::Init();
		ZL_Display3D::InitShadowMapping();
		::Init();
		imcLit.Play();
		imcMusic.Play();
	}

	virtual void AfterFrame() { ::Draw(); }
} SignalWalk;


static const unsigned int IMCLIT_OrderTable[] = {
	0x000000001,
};
static const unsigned char IMCLIT_PatternData[] = {
	0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
};
static const unsigned char IMCLIT_PatternLookupTable[] = { 0, 1, 1, 1, 1, 1, 1, 1, };
static const TImcSongEnvelope IMCLIT_EnvList[] = {
	{ 0, 256, 65, 8, 16, 255, true, 255, },
};
static TImcSongEnvelopeCounter IMCLIT_EnvCounterList[] = {
	{ 0, 0, 256 }, { -1, -1, 256 },
};
static const TImcSongOscillator IMCLIT_OscillatorList[] = {
	{ 8, 0, IMCSONGOSCTYPE_SQUARE, 0, -1, 98, 1, 1 },
	{ 8, 127, IMCSONGOSCTYPE_SINE, 0, 0, 50, 1, 1 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 1, -1, 100, 0, 0 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 2, -1, 100, 0, 0 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 3, -1, 100, 0, 0 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 4, -1, 100, 0, 0 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 5, -1, 100, 0, 0 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 6, -1, 100, 0, 0 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 7, -1, 100, 0, 0 },
};
static const TImcSongEffect IMCLIT_EffectList[] = {
	{ 80, 0, 1, 0, IMCSONGEFFECTTYPE_LOWPASS, 1, 0 },
	{ 80, 0, 1, 0, IMCSONGEFFECTTYPE_LOWPASS, 1, 0 },
	{ 128, 0, 5188, 0, IMCSONGEFFECTTYPE_DELAY, 0, 0 },
};
static unsigned char IMCLIT_ChannelVol[8] = { 76, 100, 100, 100, 100, 100, 100, 100 };
static const unsigned char IMCLIT_ChannelEnvCounter[8] = { 0, 0, 0, 0, 0, 0, 0, 0 };
static const bool IMCLIT_ChannelStopNote[8] = { true, false, false, false, false, false, false, false };
TImcSongData imcDataIMCLIT = {
	/*LEN*/ 0x1, /*ROWLENSAMPLES*/ 2594, /*ENVLISTSIZE*/ 1, /*ENVCOUNTERLISTSIZE*/ 2, /*OSCLISTSIZE*/ 9, /*EFFECTLISTSIZE*/ 3, /*VOL*/ 100,
	IMCLIT_OrderTable, IMCLIT_PatternData, IMCLIT_PatternLookupTable, IMCLIT_EnvList, IMCLIT_EnvCounterList, IMCLIT_OscillatorList, IMCLIT_EffectList,
	IMCLIT_ChannelVol, IMCLIT_ChannelEnvCounter, IMCLIT_ChannelStopNote };
ZL_SynthImcTrack imcLit(&imcDataIMCLIT);


static const unsigned int IMCMUSIC_OrderTable[] = {
	0x000000011, 0x000000011, 0x000000011, 0x000000012, 0x000000011, 0x000000012, 0x000000012, 0x000000013,
	0x000000010,
};
static const unsigned char IMCMUSIC_PatternData[] = {
	0x30, 0, 0x35, 0, 0x34, 0, 0, 0, 0x32, 0, 0x35, 0, 0x34, 0, 0, 0,
	0x42, 0, 0x40, 0, 0x49, 0, 0x44, 0, 0x42, 0, 0x4B, 0, 0x47, 0, 0, 0,
	0, 0, 0, 0, 0, 0, 0, 255, 0, 0, 0, 0, 0, 0, 0, 0,
	0x40, 0, 0x40, 0, 0x40, 0, 0x42, 0, 0x44, 0, 0x45, 0, 0x40, 0, 0x42, 0,
};
static const unsigned char IMCMUSIC_PatternLookupTable[] = { 0, 3, 4, 4, 4, 4, 4, 4, };
static const TImcSongEnvelope IMCMUSIC_EnvList[] = {
	{ 0, 256, 203, 8, 16, 4, true, 255, },
	{ 0, 256, 2092, 24, 16, 16, true, 255, },
	{ 0, 256, 21, 24, 16, 255, true, 255, },
	{ 0, 256, 87, 8, 16, 255, true, 255, },
	{ 196, 256, 29, 8, 16, 255, true, 255, },
	{ 0, 256, 173, 8, 16, 255, true, 255, },
	{ 196, 256, 31, 8, 16, 255, true, 255, },
	{ 0, 128, 1046, 8, 16, 255, true, 255, },
};
static TImcSongEnvelopeCounter IMCMUSIC_EnvCounterList[] = {
	{ 0, 0, 256 }, { 1, 0, 0 }, { -1, -1, 256 }, { -1, -1, 128 },
	{ 1, 0, 0 }, { 2, 0, 0 }, { 2, 0, 0 }, { 3, 1, 256 },
	{ 4, 1, 256 }, { 5, 1, 256 }, { 6, 1, 256 }, { 3, 1, 256 },
	{ 7, 1, 128 },
};
static const TImcSongOscillator IMCMUSIC_OscillatorList[] = {
	{ 8, 0, IMCSONGOSCTYPE_SINE, 0, -1, 255, 1, 2 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 0, -1, 255, 4, 2 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 0, -1, 255, 5, 2 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 0, -1, 255, 6, 2 },
	{ 4, 48, IMCSONGOSCTYPE_NOISE, 0, 0, 10, 2, 3 },
	{ 4, 48, IMCSONGOSCTYPE_NOISE, 0, 1, 10, 2, 3 },
	{ 0, 106, IMCSONGOSCTYPE_SINE, 0, 2, 2, 2, 2 },
	{ 0, 106, IMCSONGOSCTYPE_SINE, 0, 3, 2, 2, 2 },
	{ 5, 0, IMCSONGOSCTYPE_SINE, 1, -1, 98, 7, 8 },
	{ 6, 0, IMCSONGOSCTYPE_SINE, 1, -1, 98, 9, 10 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 1, -1, 0, 11, 12 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 2, -1, 100, 0, 0 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 3, -1, 100, 0, 0 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 4, -1, 100, 0, 0 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 5, -1, 100, 0, 0 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 6, -1, 100, 0, 0 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 7, -1, 100, 0, 0 },
};
static const TImcSongEffect IMCMUSIC_EffectList[] = {
	{ 13208, 324, 1, 0, IMCSONGEFFECTTYPE_OVERDRIVE, 0, 2 },
	{ 27, 142, 1, 0, IMCSONGEFFECTTYPE_RESONANCE, 2, 2 },
	{ 0, 0, 16536, 0, IMCSONGEFFECTTYPE_DELAY, 0, 0 },
	{ 6350, 913, 1, 1, IMCSONGEFFECTTYPE_OVERDRIVE, 0, 2 },
	{ 44, 0, 16536, 1, IMCSONGEFFECTTYPE_DELAY, 0, 0 },
};
static unsigned char IMCMUSIC_ChannelVol[8] = { 71, 110, 100, 100, 100, 100, 100, 100 };
static const unsigned char IMCMUSIC_ChannelEnvCounter[8] = { 0, 2, 0, 0, 0, 0, 0, 0 };
static const bool IMCMUSIC_ChannelStopNote[8] = { false, true, false, false, false, false, false, false };
TImcSongData imcDataIMCMUSIC = {
	/*LEN*/ 0x9, /*ROWLENSAMPLES*/ 5512, /*ENVLISTSIZE*/ 8, /*ENVCOUNTERLISTSIZE*/ 13, /*OSCLISTSIZE*/ 17, /*EFFECTLISTSIZE*/ 5, /*VOL*/ 20,
	IMCMUSIC_OrderTable, IMCMUSIC_PatternData, IMCMUSIC_PatternLookupTable, IMCMUSIC_EnvList, IMCMUSIC_EnvCounterList, IMCMUSIC_OscillatorList, IMCMUSIC_EffectList,
	IMCMUSIC_ChannelVol, IMCMUSIC_ChannelEnvCounter, IMCMUSIC_ChannelStopNote };
ZL_SynthImcTrack imcMusic(&imcDataIMCMUSIC);


static const unsigned int IMCTURN_OrderTable[] = {
	0x000000001,
};
static const unsigned char IMCTURN_PatternData[] = {
	0x50, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
};
static const unsigned char IMCTURN_PatternLookupTable[] = { 0, 1, 1, 1, 1, 1, 1, 1, };
static const TImcSongEnvelope IMCTURN_EnvList[] = {
	{ 0, 256, 145, 0, 24, 255, true, 255, },
	{ 0, 256, 143, 27, 255, 255, true, 255, },
	{ 0, 256, 1482, 9, 4, 255, true, 255, },
};
static TImcSongEnvelopeCounter IMCTURN_EnvCounterList[] = {
	{ 0, 0, 128 }, { 1, 0, 18 }, { 2, 0, 254 }, { -1, -1, 256 },
};
static const TImcSongOscillator IMCTURN_OscillatorList[] = {
	{ 6, 200, IMCSONGOSCTYPE_SINE, 0, -1, 132, 1, 2 },
	{ 8, 0, IMCSONGOSCTYPE_NOISE, 0, 0, 56, 3, 3 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 1, -1, 100, 0, 0 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 2, -1, 100, 0, 0 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 3, -1, 100, 0, 0 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 4, -1, 100, 0, 0 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 5, -1, 100, 0, 0 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 6, -1, 100, 0, 0 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 7, -1, 100, 0, 0 },
};
static const TImcSongEffect IMCTURN_EffectList[] = {
	{ 66, 80, 1, 0, IMCSONGEFFECTTYPE_RESONANCE, 3, 3 },
};
static unsigned char IMCTURN_ChannelVol[8] = { 143, 100, 100, 100, 100, 100, 100, 100 };
static const unsigned char IMCTURN_ChannelEnvCounter[8] = { 0, 0, 0, 0, 0, 0, 0, 0 };
static const bool IMCTURN_ChannelStopNote[8] = { true, false, false, false, false, false, false, false };
TImcSongData imcDataIMCTURN = {
	/*LEN*/ 0x1, /*ROWLENSAMPLES*/ 2594, /*ENVLISTSIZE*/ 3, /*ENVCOUNTERLISTSIZE*/ 4, /*OSCLISTSIZE*/ 9, /*EFFECTLISTSIZE*/ 1, /*VOL*/ 60,
	IMCTURN_OrderTable, IMCTURN_PatternData, IMCTURN_PatternLookupTable, IMCTURN_EnvList, IMCTURN_EnvCounterList, IMCTURN_OscillatorList, IMCTURN_EffectList,
	IMCTURN_ChannelVol, IMCTURN_ChannelEnvCounter, IMCTURN_ChannelStopNote };
ZL_Sound sndTurn(ZL_SynthImcTrack::LoadAsSample(&imcDataIMCTURN));


static const unsigned int IMCTURN2_OrderTable[] = {
	0x000000001,
};
static const unsigned char IMCTURN2_PatternData[] = {
	0x50, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
};
static const unsigned char IMCTURN2_PatternLookupTable[] = { 0, 1, 1, 1, 1, 1, 1, 1, };
static const TImcSongEnvelope IMCTURN2_EnvList[] = {
	{ 0, 256, 145, 0, 24, 255, true, 255, },
	{ 0, 256, 143, 27, 255, 255, true, 255, },
	{ 0, 256, 45, 31, 4, 255, true, 255, },
};
static TImcSongEnvelopeCounter IMCTURN2_EnvCounterList[] = {
	{ 0, 0, 128 }, { 1, 0, 18 }, { 2, 0, 98 }, { -1, -1, 256 },
};
static const TImcSongOscillator IMCTURN2_OscillatorList[] = {
	{ 6, 200, IMCSONGOSCTYPE_SINE, 0, -1, 132, 1, 2 },
	{ 8, 0, IMCSONGOSCTYPE_NOISE, 0, 0, 56, 3, 3 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 1, -1, 100, 0, 0 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 2, -1, 100, 0, 0 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 3, -1, 100, 0, 0 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 4, -1, 100, 0, 0 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 5, -1, 100, 0, 0 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 6, -1, 100, 0, 0 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 7, -1, 100, 0, 0 },
};
static const TImcSongEffect IMCTURN2_EffectList[] = {
	{ 66, 80, 1, 0, IMCSONGEFFECTTYPE_RESONANCE, 3, 3 },
};
static unsigned char IMCTURN2_ChannelVol[8] = { 143, 100, 100, 100, 100, 100, 100, 100 };
static const unsigned char IMCTURN2_ChannelEnvCounter[8] = { 0, 0, 0, 0, 0, 0, 0, 0 };
static const bool IMCTURN2_ChannelStopNote[8] = { true, false, false, false, false, false, false, false };
TImcSongData imcDataIMCTURN2 = {
	/*LEN*/ 0x1, /*ROWLENSAMPLES*/ 2594, /*ENVLISTSIZE*/ 3, /*ENVCOUNTERLISTSIZE*/ 4, /*OSCLISTSIZE*/ 9, /*EFFECTLISTSIZE*/ 1, /*VOL*/ 60,
	IMCTURN2_OrderTable, IMCTURN2_PatternData, IMCTURN2_PatternLookupTable, IMCTURN2_EnvList, IMCTURN2_EnvCounterList, IMCTURN2_OscillatorList, IMCTURN2_EffectList,
	IMCTURN2_ChannelVol, IMCTURN2_ChannelEnvCounter, IMCTURN2_ChannelStopNote };
ZL_Sound sndTurn2(ZL_SynthImcTrack::LoadAsSample(&imcDataIMCTURN2));


static const unsigned int IMCWIN_OrderTable[] = {
	0x000000001,
};
static const unsigned char IMCWIN_PatternData[] = {
	0x60, 0x60, 0x64, 0x67, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 255, 0,
};
static const unsigned char IMCWIN_PatternLookupTable[] = { 0, 1, 1, 1, 1, 1, 1, 1, };
static const TImcSongEnvelope IMCWIN_EnvList[] = {
	{ 0, 256, 174, 8, 16, 255, true, 255, },
};
static TImcSongEnvelopeCounter IMCWIN_EnvCounterList[] = {
	{ 0, 0, 256 }, { -1, -1, 256 },
};
static const TImcSongOscillator IMCWIN_OscillatorList[] = {
	{ 8, 0, IMCSONGOSCTYPE_SINE, 0, -1, 255, 1, 1 },
	{ 10, 0, IMCSONGOSCTYPE_SINE, 0, 0, 255, 1, 1 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 1, -1, 100, 0, 0 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 2, -1, 100, 0, 0 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 3, -1, 100, 0, 0 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 4, -1, 100, 0, 0 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 5, -1, 100, 0, 0 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 6, -1, 100, 0, 0 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 7, -1, 100, 0, 0 },
};
static const TImcSongEffect IMCWIN_EffectList[] = {
	{ 117, 0, 13230, 0, IMCSONGEFFECTTYPE_DELAY, 0, 0 },
	{ 255, 0, 1, 0, IMCSONGEFFECTTYPE_HIGHPASS, 1, 0 },
};
static unsigned char IMCWIN_ChannelVol[8] = { 112, 100, 100, 100, 100, 100, 100, 100 };
static const unsigned char IMCWIN_ChannelEnvCounter[8] = { 0, 0, 0, 0, 0, 0, 0, 0 };
static const bool IMCWIN_ChannelStopNote[8] = { true, false, false, false, false, false, false, false };
TImcSongData imcDataIMCWIN = {
	/*LEN*/ 0x1, /*ROWLENSAMPLES*/ 6615, /*ENVLISTSIZE*/ 1, /*ENVCOUNTERLISTSIZE*/ 2, /*OSCLISTSIZE*/ 9, /*EFFECTLISTSIZE*/ 2, /*VOL*/ 100,
	IMCWIN_OrderTable, IMCWIN_PatternData, IMCWIN_PatternLookupTable, IMCWIN_EnvList, IMCWIN_EnvCounterList, IMCWIN_OscillatorList, IMCWIN_EffectList,
	IMCWIN_ChannelVol, IMCWIN_ChannelEnvCounter, IMCWIN_ChannelStopNote };
ZL_Sound sndWin(ZL_SynthImcTrack::LoadAsSample(&imcDataIMCWIN));


static const unsigned int IMCSTART_OrderTable[] = {
	0x000000001,
};
static const unsigned char IMCSTART_PatternData[] = {
	0x57, 0x59, 0x5B, 0x60, 0x62, 0x64, 0x65, 0x67, 0, 0, 0, 0, 0, 0, 255, 0,
};
static const unsigned char IMCSTART_PatternLookupTable[] = { 0, 1, 1, 1, 1, 1, 1, 1, };
static const TImcSongEnvelope IMCSTART_EnvList[] = {
	{ 0, 256, 174, 8, 16, 255, true, 255, },
};
static TImcSongEnvelopeCounter IMCSTART_EnvCounterList[] = {
	{ 0, 0, 256 }, { -1, -1, 256 },
};
static const TImcSongOscillator IMCSTART_OscillatorList[] = {
	{ 8, 0, IMCSONGOSCTYPE_SINE, 0, -1, 255, 1, 1 },
	{ 10, 0, IMCSONGOSCTYPE_SINE, 0, 0, 255, 1, 1 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 1, -1, 100, 0, 0 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 2, -1, 100, 0, 0 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 3, -1, 100, 0, 0 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 4, -1, 100, 0, 0 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 5, -1, 100, 0, 0 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 6, -1, 100, 0, 0 },
	{ 8, 0, IMCSONGOSCTYPE_SINE, 7, -1, 100, 0, 0 },
};
static const TImcSongEffect IMCSTART_EffectList[] = {
	{ 117, 0, 13230, 0, IMCSONGEFFECTTYPE_DELAY, 0, 0 },
	{ 255, 0, 1, 0, IMCSONGEFFECTTYPE_HIGHPASS, 1, 0 },
};
static unsigned char IMCSTART_ChannelVol[8] = { 112, 100, 100, 100, 100, 100, 100, 100 };
static const unsigned char IMCSTART_ChannelEnvCounter[8] = { 0, 0, 0, 0, 0, 0, 0, 0 };
static const bool IMCSTART_ChannelStopNote[8] = { true, false, false, false, false, false, false, false };
TImcSongData imcDataIMCSTART = {
	/*LEN*/ 0x1, /*ROWLENSAMPLES*/ 6615, /*ENVLISTSIZE*/ 1, /*ENVCOUNTERLISTSIZE*/ 2, /*OSCLISTSIZE*/ 9, /*EFFECTLISTSIZE*/ 2, /*VOL*/ 100,
	IMCSTART_OrderTable, IMCSTART_PatternData, IMCSTART_PatternLookupTable, IMCSTART_EnvList, IMCSTART_EnvCounterList, IMCSTART_OscillatorList, IMCSTART_EffectList,
	IMCSTART_ChannelVol, IMCSTART_ChannelEnvCounter, IMCSTART_ChannelStopNote };
ZL_Sound sndStart(ZL_SynthImcTrack::LoadAsSample(&imcDataIMCSTART));
