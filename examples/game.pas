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

var printChar : (char): void;
var printInteger : (int32): void;
var printSingle : (single): void;
var printString : (^char): void;
var InitWindow : (int64, int64, ^char): void;
var CloseWindow : (): void;
var SetTargetFPS : (int64): void;
var WindowShouldClose : (): boolean;
var BeginDrawing : (): void;
var EndDrawing : (): void;
var ClearBackground : (TColor): void;
var DrawText : (^char, int64, int64, int64, TColor): void;
var LoadTexture : (^char): TTexture;
var DrawTexturePro : (TTexture, TRectangle, TRectangle, TVector2, single, TColor): void;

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

begin
  var RAYWHITE : TColor;
  var LIGHTGRAY : TColor;
  RAYWHITE.r := '\xF5';
  RAYWHITE.g := '\xF5';
  RAYWHITE.b := '\xF5';
  RAYWHITE.a := '\xFF';
  LIGHTGRAY.r := '\xC8';
  LIGHTGRAY.g := '\xC8';
  LIGHTGRAY.b := '\xC8';
  LIGHTGRAY.a := '\xFF';

  var width : int64 := 800;
  var height : int64 := 450;
  InitWindow(width, height, @"raylib window");
  SetTargetFPS(60);

  var playerSprite : TTexture := LoadTexture(@"sprite.png");
  printTexture(playerSprite);

  var playerSourceRect : TRectangle;
  playerSourceRect.x := 0.0;
  playerSourceRect.y := 0.0;
  playerSourceRect.width := 178.0;
  playerSourceRect.height := 288.0;
  printRectangle(playerSourceRect);
  var playerDestRect : TRectangle;
  playerDestRect.x := 190.0;
  playerDestRect.y := 200.0;
  playerDestRect.width := 178.0;
  playerDestRect.height := 288.0;
  printRectangle(playerDestRect);

  var origin: TVector2;
  origin.x := 0.0;
  origin.y := 0.0;

  while not WindowShouldClose() do
  begin
    BeginDrawing();
      ClearBackground(RAYWHITE);
      DrawText(@"Congrats! You created your first window!", 190, 200, 20, LIGHTGRAY);
      DrawTexturePro(playerSprite, playerSourceRect, playerDestRect, origin, 0.0, RAYWHITE);
    EndDrawing();
  end;
  CloseWindow();
end