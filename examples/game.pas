type
  TColor = record
    r: char;
    g: char;
    b: char;
    a: char;
  end;

  TTexture = record
    id: int32;
    width: int32;
    height: int32;
    mipmaps: int32;
    format: int32;
  end;

  TRectangle = record
    x: single;
    y: single;
    width: single;
    height: single;
  end;

  TVector2 = record
    x: single;
    y: single;
  end;

extern var printChar : (char): void;
extern var printInteger : (int32): void;
extern var printSingle : (single): void;
extern var printString : (^char): void;
extern var InitWindow : (int64, int64, ^char): void;
extern var CloseWindow : (): void;
extern var SetTargetFPS : (int64): void;
extern var WindowShouldClose : (): boolean;
extern var BeginDrawing : (): void;
extern var EndDrawing : (): void;
extern var ClearBackground : (TColor): void;
extern var DrawText : (^char, int64, int64, int64, TColor): void;
extern var LoadTexture : (^char): TTexture;
extern var DrawTexturePro : (TTexture, TRectangle, TRectangle, TVector2, single, TColor): void;

procedure printTexture(texture: TTexture);
begin
  printString(@"Texture id: ");
  printInteger(texture.id);
  printString(@" width: ");
  printInteger(texture.width);
  printString(@" height: ");
  printInteger(texture.height);
  printString(@" mipmaps: ");
  printInteger(texture.mipmaps);
  printString(@" format: ");
  printInteger(texture.format);
  printChar('\n');
end

procedure printRectangle(rect: TRectangle);
begin
  printString(@"Rectangle x: ");
  printSingle(rect.x);
  printString(@" y: ");
  printSingle(rect.y);
  printString(@" width: ");
  printSingle(rect.width);
  printString(@" height: ");
  printSingle(rect.height);
  printChar('\n');
end

var
  RAYWHITE : TColor;
  LIGHTGRAY : TColor;
  playerSprite : TTexture;
  playerSpriteRect : TRectangle;
  playerRect : TRectangle;
  width : int64;
  height : int64;

procedure UpdateGame();
begin
  playerRect.x := playerRect.x + 10.0;
end

procedure DrawGame();
begin
  var origin: TVector2;
  origin.x := 0.0;
  origin.y := 0.0;

  BeginDrawing();
    ClearBackground(RAYWHITE);
    DrawTexturePro(playerSprite, playerSpriteRect, playerRect, origin, 0.0, RAYWHITE);
  EndDrawing();
end

begin
  RAYWHITE.r := '\xF5';
  RAYWHITE.g := '\xF5';
  RAYWHITE.b := '\xF5';
  RAYWHITE.a := '\xFF';
  LIGHTGRAY.r := '\xC8';
  LIGHTGRAY.g := '\xC8';
  LIGHTGRAY.b := '\xC8';
  LIGHTGRAY.a := '\xFF';
  width := 800;
  height := 450;

  playerSpriteRect.x := 0.0;
  playerSpriteRect.y := 0.0;
  playerSpriteRect.width := 178.0;
  playerSpriteRect.height := 288.0;
  printRectangle(playerSpriteRect);

  playerRect := playerSpriteRect;
  playerRect.x := 190.0;
  playerRect.y := 200.0;
  printRectangle(playerRect);

  InitWindow(width, height, @"raylib window");
  SetTargetFPS(60);

  playerSprite := LoadTexture(@"sprite.png");
  printTexture(playerSprite);

  while not WindowShouldClose() do
  begin
    UpdateGame();
    DrawGame();
  end;
  CloseWindow();
end