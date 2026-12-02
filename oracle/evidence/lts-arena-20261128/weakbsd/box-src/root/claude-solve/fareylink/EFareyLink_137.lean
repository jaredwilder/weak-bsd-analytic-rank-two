import ClaudeE34FareyChecks
import Mathlib
/-!
E137 = twist of E32 by chi137 (Legendre symbol mod 137). Exact level-32 Farey
(continued-fraction) paths infinity -> 0 -> a/137, chi137-weighted, shown to be
an explicit integer combination of the 48 S-rows and 48 U-rows of P1(Z/32Z).
Reuses the Claude E34 Vertex / Sidx / Uidx / U2idx / canonicalProjectiveNat.
-/
namespace E137Farey
open E34ManinCertificate
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

def chi137 (a:Nat) : ℤ :=
  if a % 137 = 0 then 0 else if a^68 % 137 = 1 then 1 else -1

def FareyPath137 : Fin 137 → List FareyEdge := ![
  [],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 137, 1, 26⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 68, 1, 41⟩, ⟨2, -1, 137, -68, 29⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 45, 1, 6⟩, ⟨1, -1, 46, -45, 35⟩, ⟨3, 1, 137, 46, 31⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 34, 1, 33⟩, ⟨4, -1, 137, -34, 15⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 27, 1, 20⟩, ⟨2, -1, 55, -27, 4⟩, ⟨5, 2, 137, 55, 32⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 22, 1, 34⟩, ⟨1, -1, 23, -22, 7⟩, ⟨6, 1, 137, 23, 32⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 19, 1, 28⟩, ⟨1, -1, 20, -19, 41⟩, ⟨2, 1, 39, 20, 13⟩, ⟨7, -2, 137, -39, 18⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 17, 1, 18⟩, ⟨8, -1, 137, -17, 24⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 15, 1, 16⟩, ⟨4, -1, 61, -15, 6⟩, ⟨9, 4, 137, 61, 22⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 13, 1, 6⟩, ⟨1, -1, 14, -13, 35⟩, ⟨3, 1, 41, 14, 31⟩, ⟨10, -3, 137, -41, 32⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 12, 1, 42⟩, ⟨2, -1, 25, -12, 21⟩, ⟨11, 2, 137, 25, 18⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 11, 1, 4⟩, ⟨2, -1, 23, -11, 20⟩, ⟨5, 2, 57, 23, 16⟩, ⟨12, -5, 137, -57, 16⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 10, 1, 39⟩, ⟨1, -1, 11, -10, 3⟩, ⟨2, 1, 21, 11, 32⟩, ⟨13, -2, 137, -21, 20⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 9, 1, 26⟩, ⟨1, -1, 10, -9, 38⟩, ⟨4, 1, 39, 10, 7⟩, ⟨5, -4, 49, -39, 10⟩, ⟨14, 5, 137, 49, 10⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 9, 1, 26⟩, ⟨7, -1, 64, -9, 0⟩, ⟨15, 7, 137, 64, 1⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 8, 1, 45⟩, ⟨1, -1, 9, -8, 25⟩, ⟨2, 1, 17, 9, 26⟩, ⟨7, -2, 60, -17, 41⟩, ⟨16, 7, 137, 60, 29⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 8, 1, 45⟩, ⟨17, -1, 137, -8, 25⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 7, 1, 24⟩, ⟨1, -1, 8, -7, 45⟩, ⟨2, 1, 15, 8, 25⟩, ⟨3, -2, 23, -15, 24⟩, ⟨5, 3, 38, 23, 39⟩, ⟨18, -5, 137, -38, 11⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 7, 1, 24⟩, ⟨4, -1, 29, -7, 14⟩, ⟨5, 4, 36, 29, 43⟩, ⟨19, -5, 137, -36, 29⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 6, 1, 38⟩, ⟨1, -1, 7, -6, 23⟩, ⟨6, 1, 41, 7, 16⟩, ⟨7, -6, 48, -41, 47⟩, ⟨20, 7, 137, 48, 17⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 6, 1, 38⟩, ⟨1, -1, 7, -6, 23⟩, ⟨2, 1, 13, 7, 4⟩, ⟨21, -2, 137, -13, 28⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 6, 1, 38⟩, ⟨4, -1, 25, -6, 11⟩, ⟨9, 4, 56, 25, 46⟩, ⟨22, -9, 137, -56, 9⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 5, 1, 14⟩, ⟨1, -1, 6, -5, 37⟩, ⟨23, 1, 137, 6, 23⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 5, 1, 14⟩, ⟨1, -1, 6, -5, 37⟩, ⟨3, 1, 17, 6, 7⟩, ⟨7, -3, 40, -17, 46⟩, ⟨24, 7, 137, 40, 9⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 5, 1, 14⟩, ⟨2, -1, 11, -5, 18⟩, ⟨25, 2, 137, 11, 20⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 5, 1, 14⟩, ⟨3, -1, 16, -5, 47⟩, ⟨4, 3, 21, 16, 17⟩, ⟨11, -4, 58, -21, 36⟩, ⟨26, 11, 137, 58, 11⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 5, 1, 14⟩, ⟨13, -1, 66, -5, 38⟩, ⟨27, 13, 137, 66, 19⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 4, 1, 41⟩, ⟨1, -1, 5, -4, 13⟩, ⟨9, 1, 44, 5, 44⟩, ⟨28, -9, 137, -44, 21⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 4, 1, 41⟩, ⟨1, -1, 5, -4, 13⟩, ⟨3, 1, 14, 5, 34⟩, ⟨4, -3, 19, -14, 7⟩, ⟨7, 4, 33, 19, 20⟩, ⟨11, -7, 52, -33, 42⟩, ⟨29, 11, 137, 52, 21⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 4, 1, 41⟩, ⟨1, -1, 5, -4, 13⟩, ⟨2, 1, 9, 5, 30⟩, ⟨7, -2, 32, -9, 0⟩, ⟨30, 7, 137, 32, 1⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 4, 1, 41⟩, ⟨2, -1, 9, -4, 29⟩, ⟨5, 2, 22, 9, 38⟩, ⟨7, -5, 31, -22, 23⟩, ⟨12, 7, 53, 31, 4⟩, ⟨31, -12, 137, -53, 20⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 4, 1, 41⟩, ⟨3, -1, 13, -4, 13⟩, ⟨4, 3, 17, 13, 30⟩, ⟨7, -4, 30, -17, 33⟩, ⟨32, 7, 137, 30, 15⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 4, 1, 41⟩, ⟨6, -1, 25, -4, 29⟩, ⟨7, 6, 29, 25, 14⟩, ⟨13, -7, 54, -29, 37⟩, ⟨33, 13, 137, 54, 7⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 4, 1, 41⟩, ⟨34, -1, 137, -4, 29⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 3, 1, 12⟩, ⟨1, -1, 4, -3, 43⟩, ⟨11, 1, 43, 4, 13⟩, ⟨12, -11, 47, -43, 28⟩, ⟨35, 12, 137, 47, 24⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 3, 1, 12⟩, ⟨1, -1, 4, -3, 43⟩, ⟨5, 1, 19, 4, 13⟩, ⟨36, -5, 137, -19, 6⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 3, 1, 12⟩, ⟨1, -1, 4, -3, 43⟩, ⟨3, 1, 11, 4, 13⟩, ⟨7, -3, 26, -11, 37⟩, ⟨10, 7, 37, 26, 19⟩, ⟨37, -10, 137, -37, 4⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 3, 1, 12⟩, ⟨1, -1, 4, -3, 43⟩, ⟨2, 1, 7, 4, 29⟩, ⟨3, -2, 11, -7, 12⟩, ⟨5, 3, 18, 11, 34⟩, ⟨38, -5, 137, -18, 31⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 3, 1, 12⟩, ⟨1, -1, 4, -3, 43⟩, ⟨2, 1, 7, 4, 29⟩, ⟨39, -2, 137, -7, 18⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 3, 1, 12⟩, ⟨2, -1, 7, -3, 28⟩, ⟨5, 2, 17, 7, 24⟩, ⟨7, -5, 24, -17, 45⟩, ⟨40, 7, 137, 24, 25⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 3, 1, 12⟩, ⟨2, -1, 7, -3, 28⟩, ⟨3, 2, 10, 7, 38⟩, ⟨41, -3, 137, -10, 7⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 3, 1, 12⟩, ⟨3, -1, 10, -3, 37⟩, ⟨4, 3, 13, 10, 19⟩, ⟨19, -4, 62, -13, 39⟩, ⟨42, 19, 137, 62, 15⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 3, 1, 12⟩, ⟨5, -1, 16, -3, 47⟩, ⟨11, 5, 35, 16, 17⟩, ⟨16, -11, 51, -35, 16⟩, ⟨43, 16, 137, 51, 28⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 3, 1, 12⟩, ⟨8, -1, 25, -3, 6⟩, ⟨9, 8, 28, 25, 44⟩, ⟨44, -9, 137, -28, 5⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 3, 1, 12⟩, ⟨22, -1, 67, -3, 32⟩, ⟨45, 22, 137, 67, 12⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 2, 1, 33⟩, ⟨1, -1, 3, -2, 11⟩, ⟨46, 1, 137, 3, 12⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 2, 1, 33⟩, ⟨1, -1, 3, -2, 11⟩, ⟨11, 1, 32, 3, 0⟩, ⟨12, -11, 35, -32, 1⟩, ⟨47, 12, 137, 35, 12⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 2, 1, 33⟩, ⟨1, -1, 3, -2, 11⟩, ⟨6, 1, 17, 3, 20⟩, ⟨7, -6, 20, -17, 42⟩, ⟨48, 7, 137, 20, 21⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 2, 1, 33⟩, ⟨1, -1, 3, -2, 11⟩, ⟨4, 1, 11, 3, 10⟩, ⟨5, -4, 14, -11, 34⟩, ⟨49, 5, 137, 14, 31⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 2, 1, 33⟩, ⟨1, -1, 3, -2, 11⟩, ⟨3, 1, 8, 3, 46⟩, ⟨4, -3, 11, -8, 9⟩, ⟨23, 4, 63, 11, 22⟩, ⟨50, -23, 137, -63, 26⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 2, 1, 33⟩, ⟨1, -1, 3, -2, 11⟩, ⟨3, 1, 8, 3, 46⟩, ⟨16, -3, 43, -8, 9⟩, ⟨51, 16, 137, 43, 20⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 2, 1, 33⟩, ⟨1, -1, 3, -2, 11⟩, ⟨2, 1, 5, 3, 8⟩, ⟨3, -2, 8, -5, 46⟩, ⟨8, 3, 21, 8, 9⟩, ⟨11, -8, 29, -21, 8⟩, ⟨52, 11, 137, 29, 22⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 2, 1, 33⟩, ⟨1, -1, 3, -2, 11⟩, ⟨2, 1, 5, 3, 8⟩, ⟨5, -2, 13, -5, 8⟩, ⟨12, 5, 31, 13, 20⟩, ⟨53, -12, 137, -31, 26⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 2, 1, 33⟩, ⟨1, -1, 3, -2, 11⟩, ⟨2, 1, 5, 3, 8⟩, ⟨13, -2, 33, -5, 28⟩, ⟨54, 13, 137, 33, 26⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 2, 1, 33⟩, ⟨2, -1, 5, -2, 7⟩, ⟨55, 2, 137, 5, 30⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 2, 1, 33⟩, ⟨2, -1, 5, -2, 7⟩, ⟨9, 2, 22, 5, 40⟩, ⟨56, -9, 137, -22, 27⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 2, 1, 33⟩, ⟨2, -1, 5, -2, 7⟩, ⟨5, 2, 12, 5, 44⟩, ⟨57, -5, 137, -12, 21⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 2, 1, 33⟩, ⟨2, -1, 5, -2, 7⟩, ⟨3, 2, 7, 5, 20⟩, ⟨11, -3, 26, -7, 39⟩, ⟨58, 11, 137, 26, 11⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 2, 1, 33⟩, ⟨3, -1, 7, -2, 19⟩, ⟨28, 3, 65, 7, 8⟩, ⟨59, -28, 137, -65, 8⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 2, 1, 33⟩, ⟨3, -1, 7, -2, 19⟩, ⟨4, 3, 9, 7, 16⟩, ⟨7, -4, 16, -9, 47⟩, ⟨60, 7, 137, 16, 17⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 2, 1, 33⟩, ⟨4, -1, 9, -2, 15⟩, ⟨61, 4, 137, 9, 2⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 2, 1, 33⟩, ⟨4, -1, 9, -2, 15⟩, ⟨5, 4, 11, 9, 28⟩, ⟨19, -5, 42, -11, 33⟩, ⟨62, 19, 137, 42, 27⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 2, 1, 33⟩, ⟨5, -1, 11, -2, 27⟩, ⟨6, 5, 13, 11, 24⟩, ⟨17, -6, 37, -13, 24⟩, ⟨23, 17, 50, 37, 39⟩, ⟨63, -23, 137, -50, 31⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 2, 1, 33⟩, ⟨7, -1, 15, -2, 3⟩, ⟨64, 7, 137, 15, 24⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 2, 1, 33⟩, ⟨9, -1, 19, -2, 11⟩, ⟨28, 9, 59, 19, 10⟩, ⟨65, -28, 137, -59, 30⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 2, 1, 33⟩, ⟨13, -1, 27, -2, 27⟩, ⟨66, 13, 137, 27, 4⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 2, 1, 33⟩, ⟨22, -1, 45, -2, 23⟩, ⟨67, 22, 137, 45, 6⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 2, 1, 33⟩, ⟨68, -1, 137, -2, 15⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨1, -1, 2, -1, 40⟩, ⟨69, 1, 137, 2, 19⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨1, -1, 2, -1, 40⟩, ⟨23, 1, 45, 2, 11⟩, ⟨70, -23, 137, -45, 28⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨1, -1, 2, -1, 40⟩, ⟨14, 1, 27, 2, 7⟩, ⟨71, -14, 137, -27, 30⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨1, -1, 2, -1, 40⟩, ⟨10, 1, 19, 2, 23⟩, ⟨31, -10, 59, -19, 24⟩, ⟨72, 31, 137, 59, 4⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨1, -1, 2, -1, 40⟩, ⟨8, 1, 15, 2, 31⟩, ⟨73, -8, 137, -15, 10⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨1, -1, 2, -1, 40⟩, ⟨6, 1, 11, 2, 7⟩, ⟨7, -6, 13, -11, 10⟩, ⟨20, 7, 37, 13, 10⟩, ⟨27, -20, 50, -37, 34⟩, ⟨74, 27, 137, 50, 3⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨1, -1, 2, -1, 40⟩, ⟨5, 1, 9, 2, 19⟩, ⟨6, -5, 11, -9, 6⟩, ⟨23, 6, 42, 11, 40⟩, ⟨75, -23, 137, -42, 7⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨1, -1, 2, -1, 40⟩, ⟨5, 1, 9, 2, 19⟩, ⟨76, -5, 137, -9, 32⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨1, -1, 2, -1, 40⟩, ⟨4, 1, 7, 2, 15⟩, ⟨5, -4, 9, -7, 18⟩, ⟨9, 5, 16, 9, 47⟩, ⟨77, -9, 137, -16, 17⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨1, -1, 2, -1, 40⟩, ⟨4, 1, 7, 2, 15⟩, ⟨37, -4, 65, -7, 26⟩, ⟨78, 37, 137, 65, 26⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨1, -1, 2, -1, 40⟩, ⟨3, 1, 5, 2, 27⟩, ⟨4, -3, 7, -5, 14⟩, ⟨15, 4, 26, 7, 34⟩, ⟨79, -15, 137, -26, 23⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨1, -1, 2, -1, 40⟩, ⟨3, 1, 5, 2, 27⟩, ⟨7, -3, 12, -5, 41⟩, ⟨80, 7, 137, 12, 13⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨1, -1, 2, -1, 40⟩, ⟨3, 1, 5, 2, 27⟩, ⟨13, -3, 22, -5, 33⟩, ⟨81, 13, 137, 22, 7⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨1, -1, 2, -1, 40⟩, ⟨3, 1, 5, 2, 27⟩, ⟨82, -3, 137, -5, 4⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨1, -1, 2, -1, 40⟩, ⟨2, 1, 3, 2, 23⟩, ⟨3, -2, 5, -3, 26⟩, ⟨20, 3, 33, 5, 6⟩, ⟨83, -20, 137, -33, 8⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨1, -1, 2, -1, 40⟩, ⟨2, 1, 3, 2, 23⟩, ⟨3, -2, 5, -3, 26⟩, ⟨8, 3, 13, 5, 26⟩, ⟨19, -8, 31, -13, 14⟩, ⟨84, 19, 137, 31, 8⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨1, -1, 2, -1, 40⟩, ⟨2, 1, 3, 2, 23⟩, ⟨3, -2, 5, -3, 26⟩, ⟨5, 3, 8, 5, 45⟩, ⟨13, -5, 21, -8, 25⟩, ⟨18, 13, 29, 21, 26⟩, ⟨85, -18, 137, -29, 12⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨1, -1, 2, -1, 40⟩, ⟨2, 1, 3, 2, 23⟩, ⟨5, -2, 8, -3, 45⟩, ⟨27, 5, 43, 8, 25⟩, ⟨86, -27, 137, -43, 14⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨1, -1, 2, -1, 40⟩, ⟨2, 1, 3, 2, 23⟩, ⟨5, -2, 8, -3, 45⟩, ⟨7, 5, 11, 8, 25⟩, ⟨40, -7, 63, -11, 12⟩, ⟨87, 40, 137, 63, 8⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨1, -1, 2, -1, 40⟩, ⟨2, 1, 3, 2, 23⟩, ⟨7, -2, 11, -3, 24⟩, ⟨9, 7, 14, 11, 39⟩, ⟨88, -9, 137, -14, 3⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨1, -1, 2, -1, 40⟩, ⟨2, 1, 3, 2, 23⟩, ⟨11, -2, 17, -3, 14⟩, ⟨13, 11, 20, 17, 43⟩, ⟨89, -13, 137, -20, 13⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨1, -1, 2, -1, 40⟩, ⟨2, 1, 3, 2, 23⟩, ⟨21, -2, 32, -3, 0⟩, ⟨23, 21, 35, 32, 1⟩, ⟨90, -23, 137, -35, 22⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨1, -1, 2, -1, 40⟩, ⟨2, 1, 3, 2, 23⟩, ⟨91, -2, 137, -3, 22⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨2, -1, 3, -1, 22⟩, ⟨45, 2, 67, 3, 2⟩, ⟨92, -45, 137, -67, 22⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨2, -1, 3, -1, 22⟩, ⟨17, 2, 25, 3, 28⟩, ⟨19, -17, 28, -25, 41⟩, ⟨93, 19, 137, 28, 29⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨2, -1, 3, -1, 22⟩, ⟨11, 2, 16, 3, 47⟩, ⟨24, -11, 35, -16, 17⟩, ⟨35, 24, 51, 35, 18⟩, ⟨94, -35, 137, -51, 6⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨2, -1, 3, -1, 22⟩, ⟨7, 2, 10, 3, 36⟩, ⟨9, -7, 13, -10, 15⟩, ⟨43, 9, 62, 13, 34⟩, ⟨95, -43, 137, -62, 19⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨2, -1, 3, -1, 22⟩, ⟨5, 2, 7, 3, 6⟩, ⟨7, -5, 10, -7, 35⟩, ⟨96, 7, 137, 10, 27⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨2, -1, 3, -1, 22⟩, ⟨5, 2, 7, 3, 6⟩, ⟨12, -5, 17, -7, 10⟩, ⟨17, 12, 24, 17, 46⟩, ⟨97, -17, 137, -24, 9⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨2, -1, 3, -1, 22⟩, ⟨3, 2, 4, 3, 42⟩, ⟨5, -3, 7, -4, 5⟩, ⟨98, 5, 137, 7, 16⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨2, -1, 3, -1, 22⟩, ⟨3, 2, 4, 3, 42⟩, ⟨5, -3, 7, -4, 5⟩, ⟨8, 5, 11, 7, 22⟩, ⟨13, -8, 18, -11, 39⟩, ⟨99, 13, 137, 18, 3⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨2, -1, 3, -1, 22⟩, ⟨3, 2, 4, 3, 42⟩, ⟨8, -3, 11, -4, 21⟩, ⟨19, 8, 26, 11, 36⟩, ⟨27, -19, 37, -26, 15⟩, ⟨100, 27, 137, 37, 30⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨2, -1, 3, -1, 22⟩, ⟨3, 2, 4, 3, 42⟩, ⟨14, -3, 19, -4, 21⟩, ⟨101, 14, 137, 19, 28⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨2, -1, 3, -1, 22⟩, ⟨3, 2, 4, 3, 42⟩, ⟨32, -3, 43, -4, 21⟩, ⟨35, 32, 47, 43, 6⟩, ⟨102, -35, 137, -47, 10⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨3, -1, 4, -1, 44⟩, ⟨103, 3, 137, 4, 5⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨3, -1, 4, -1, 44⟩, ⟨19, 3, 25, 4, 5⟩, ⟨22, -19, 29, -25, 20⟩, ⟨41, 22, 54, 29, 36⟩, ⟨104, -41, 137, -54, 27⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨3, -1, 4, -1, 44⟩, ⟨10, 3, 13, 4, 21⟩, ⟨13, -10, 17, -13, 4⟩, ⟨23, 13, 30, 17, 40⟩, ⟨105, -23, 137, -30, 19⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨3, -1, 4, -1, 44⟩, ⟨7, 3, 9, 4, 5⟩, ⟨17, -7, 22, -9, 35⟩, ⟨24, 17, 31, 22, 11⟩, ⟨41, -24, 53, -31, 30⟩, ⟨106, 41, 137, 53, 14⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨3, -1, 4, -1, 44⟩, ⟨4, 3, 5, 4, 21⟩, ⟨7, -4, 9, -5, 4⟩, ⟨25, 7, 32, 9, 0⟩, ⟨107, -25, 137, -32, 1⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨3, -1, 4, -1, 44⟩, ⟨4, 3, 5, 4, 21⟩, ⟨11, -4, 14, -5, 39⟩, ⟨15, 11, 19, 14, 27⟩, ⟨26, -15, 33, -19, 14⟩, ⟨41, 26, 52, 33, 43⟩, ⟨108, -41, 137, -52, 13⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨3, -1, 4, -1, 44⟩, ⟨4, 3, 5, 4, 21⟩, ⟨35, -4, 44, -5, 41⟩, ⟨109, 35, 137, 44, 13⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨4, -1, 5, -1, 20⟩, ⟨53, 4, 66, 5, 35⟩, ⟨110, -53, 137, -66, 15⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨4, -1, 5, -1, 20⟩, ⟨13, 4, 16, 5, 47⟩, ⟨17, -13, 21, -16, 17⟩, ⟨47, 17, 58, 21, 37⟩, ⟨111, -47, 137, -58, 23⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨4, -1, 5, -1, 20⟩, ⟨9, 4, 11, 5, 16⟩, ⟨112, -9, 137, -11, 14⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨4, -1, 5, -1, 20⟩, ⟨5, 4, 6, 5, 36⟩, ⟨14, -5, 17, -6, 27⟩, ⟨33, 14, 40, 17, 45⟩, ⟨113, -33, 137, -40, 25⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨4, -1, 5, -1, 20⟩, ⟨5, 4, 6, 5, 36⟩, ⟨114, -5, 137, -6, 11⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨5, -1, 6, -1, 35⟩, ⟨21, 5, 25, 6, 23⟩, ⟨47, -21, 56, -25, 45⟩, ⟨115, 47, 137, 56, 25⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨5, -1, 6, -1, 35⟩, ⟨6, 5, 7, 6, 11⟩, ⟨11, -6, 13, -7, 30⟩, ⟨116, 11, 137, 13, 6⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨5, -1, 6, -1, 35⟩, ⟨6, 5, 7, 6, 11⟩, ⟨35, -6, 41, -7, 18⟩, ⟨41, 35, 48, 41, 47⟩, ⟨117, -41, 137, -48, 17⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨6, -1, 7, -1, 10⟩, ⟨25, 6, 29, 7, 20⟩, ⟨31, -25, 36, -29, 42⟩, ⟨118, 31, 137, 36, 5⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨6, -1, 7, -1, 10⟩, ⟨7, 6, 8, 7, 46⟩, ⟨13, -7, 15, -8, 9⟩, ⟨20, 13, 23, 15, 10⟩, ⟨33, -20, 38, -23, 34⟩, ⟨119, 33, 137, 38, 23⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨7, -1, 8, -1, 46⟩, ⟨120, 7, 137, 8, 9⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨7, -1, 8, -1, 46⟩, ⟨8, 7, 9, 8, 9⟩, ⟨15, -8, 17, -9, 8⟩, ⟨53, 15, 60, 17, 44⟩, ⟨121, -53, 137, -60, 5⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨8, -1, 9, -1, 8⟩, ⟨57, 8, 64, 9, 0⟩, ⟨122, -57, 137, -64, 1⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨8, -1, 9, -1, 8⟩, ⟨9, 8, 10, 9, 35⟩, ⟨35, -9, 39, -10, 27⟩, ⟨44, 35, 49, 39, 24⟩, ⟨123, -44, 137, -49, 24⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨9, -1, 10, -1, 34⟩, ⟨10, 9, 11, 10, 31⟩, ⟨19, -10, 21, -11, 2⟩, ⟨124, 19, 137, 21, 14⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨10, -1, 11, -1, 30⟩, ⟨21, 10, 23, 11, 14⟩, ⟨52, -21, 57, -23, 18⟩, ⟨125, 52, 137, 57, 18⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨11, -1, 12, -1, 43⟩, ⟨23, 11, 25, 12, 13⟩, ⟨126, -23, 137, -25, 16⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨12, -1, 13, -1, 28⟩, ⟨13, 12, 14, 13, 38⟩, ⟨38, -13, 41, -14, 3⟩, ⟨127, 38, 137, 41, 2⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨14, -1, 15, -1, 18⟩, ⟨57, 14, 61, 15, 28⟩, ⟨128, -57, 137, -61, 12⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨16, -1, 17, -1, 16⟩, ⟨129, 16, 137, 17, 10⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨18, -1, 19, -1, 6⟩, ⟨19, 18, 20, 19, 44⟩, ⟨37, -19, 39, -20, 21⟩, ⟨130, 37, 137, 39, 16⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨21, -1, 22, -1, 39⟩, ⟨22, 21, 23, 22, 27⟩, ⟨131, -22, 137, -23, 2⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨26, -1, 27, -1, 14⟩, ⟨53, 26, 55, 27, 30⟩, ⟨132, -53, 137, -55, 2⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨33, -1, 34, -1, 40⟩, ⟨133, 33, 137, 34, 19⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨44, -1, 45, -1, 28⟩, ⟨45, 44, 46, 45, 38⟩, ⟨134, -45, 137, -46, 3⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨67, -1, 68, -1, 44⟩, ⟨135, 67, 137, 68, 5⟩],
  [⟨0, -1, 1, 0, 1⟩, ⟨1, 0, 1, 1, 2⟩, ⟨136, -1, 137, -1, 8⟩]
]
def row137 : Fin 96 → List Vertex := ![
  [0, 1],
  [1, 0],
  [2, 32],
  [3, 40],
  [4, 22],
  [5, 44],
  [6, 20],
  [7, 35],
  [8, 10],
  [9, 46],
  [10, 8],
  [11, 34],
  [12, 30],
  [13, 43],
  [14, 28],
  [15, 37],
  [16, 18],
  [17, 47],
  [18, 16],
  [19, 36],
  [20, 6],
  [21, 42],
  [22, 4],
  [23, 39],
  [24, 26],
  [25, 45],
  [26, 24],
  [27, 38],
  [28, 14],
  [29, 41],
  [30, 12],
  [31, 33],
  [32, 2],
  [33, 31],
  [34, 11],
  [35, 7],
  [36, 19],
  [37, 15],
  [38, 27],
  [39, 23],
  [40, 3],
  [41, 29],
  [42, 21],
  [43, 13],
  [44, 5],
  [45, 25],
  [46, 9],
  [47, 17],
  [0, 2, 1],
  [1, 0, 2],
  [2, 1, 0],
  [3, 33, 32],
  [4, 23, 40],
  [5, 42, 22],
  [6, 21, 44],
  [7, 36, 20],
  [8, 11, 35],
  [9, 46, 10],
  [10, 9, 46],
  [11, 35, 8],
  [12, 31, 34],
  [13, 41, 30],
  [14, 29, 43],
  [15, 38, 28],
  [16, 19, 37],
  [17, 47, 18],
  [18, 17, 47],
  [19, 37, 16],
  [20, 7, 36],
  [21, 44, 6],
  [22, 5, 42],
  [23, 40, 4],
  [24, 27, 39],
  [25, 45, 26],
  [26, 25, 45],
  [27, 39, 24],
  [28, 15, 38],
  [29, 43, 14],
  [30, 13, 41],
  [31, 34, 12],
  [32, 3, 33],
  [33, 32, 3],
  [34, 12, 31],
  [35, 8, 11],
  [36, 20, 7],
  [37, 16, 19],
  [38, 28, 15],
  [39, 24, 27],
  [40, 4, 23],
  [41, 30, 13],
  [42, 22, 5],
  [43, 14, 29],
  [44, 6, 21],
  [45, 26, 25],
  [46, 10, 9],
  [47, 18, 17]
]
def coef137 : Fin 96 → ℤ := ![
  1, 0, 7, 2, 3, -4, 7, 2, -3, 5, 0, 6, 7, 2, 16, 7, 0, 7, 0, 0, 0, -2, 0, 10, 0, -1, 0, 15, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 0, 0, -3, -1, -1, -1, 4, 3, -6, 0, 0, -5, -5, -5, -10, -3, -3, 0, 0, 0, 0, 0, 0, -9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
]

def pathValid137 (a: Fin 137) : Bool :=
  if chi137 a.val = 0 then true
  else match pathWalk (1,0) (FareyPath137 a) with
    | none => false
    | some z => decide (z.1*137 = (a.val:ℤ)*z.2 ∧ z.2 ≠ 0)

def bottomValid137 (a:Fin 137) : Bool :=
  (FareyPath137 a).all (fun e =>
    decide (projectiveVertices e.idx =
       canonicalProjectiveNat ((e.c%32).toNat) ((e.d%32).toNat)))

theorem every137PathValid : (List.finRange 137).all pathValid137 = true := by
  decide +kernel

theorem every137EdgeBottomValid : (List.finRange 137).all bottomValid137 = true := by
  decide +kernel

theorem row137_is_S_or_U (r:Fin 96) :
  row137 r = if h : r.val < 48 then [⟨r.val,h⟩, Sidx ⟨r.val,h⟩]
    else [⟨r.val-48,by omega⟩, Uidx ⟨r.val-48,by omega⟩, U2idx ⟨r.val-48,by omega⟩] := by
  fin_cases r <;> decide +kernel

def weighted137 (v:Vertex) : ℤ :=
  -(∑ a:Fin 137, chi137 a.val * ((FareyPath137 a).countP (fun e=>e.idx=v):ℤ))

theorem weighted137_certificate_all :
  (List.finRange 48).all (fun v => decide (weighted137 v =
     ∑ r:Fin 96, coef137 r * ((row137 r).count v:ℤ))) = true := by
  decide +kernel

theorem weighted137_certificate (v:Vertex) :
  weighted137 v = ∑ r:Fin 96, coef137 r * ((row137 r).count v:ℤ) := by
  have hv := (List.all_eq_true.mp weighted137_certificate_all) v (List.mem_finRange v)
  simpa only [decide_eq_true_eq] using hv

noncomputable section
variable {A:Type*} [AddCommGroup A]

noncomputable def chi137FareySum (M:Vertex→A) : A :=
  ∑ a:Fin 137, chi137 a.val • (-((FareyPath137 a).map (fun e=>M e.idx)).sum)

private theorem list_sum_count (M:Vertex→A) (l:List FareyEdge):
 ((l.map (fun e=>M e.idx)).sum) =
   ∑ v:Vertex, ((l.countP (fun e=>e.idx=v):ℤ)) • M v := by
 induction l with
 | nil => simp
 | cons e t ih =>
   simp only [List.map_cons,List.sum_cons,List.countP_cons]
   simp_rw [Nat.cast_add,add_zsmul]
   rw [Finset.sum_add_distrib,←ih]
   have h : (∑v:Vertex, ((if decide (e.idx=v) = true then 1 else 0 : ℕ):ℤ) • M v) = M e.idx := by
      simp
   rw [h]
   abel

private theorem vlist_count (M:Vertex→A) (r:List Vertex) :
  (∑ v:Vertex, ((r.count v:ℕ):ℤ) • M v) = (r.map M).sum := by
  induction r with
  | nil => simp
  | cons h t ih =>
      simp only [List.count_cons, List.map_cons,List.sum_cons]
      simp only [Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
      simp_rw [add_zsmul]
      rw [Finset.sum_add_distrib,ih]
      simp <;> abel

private theorem sum_eq_weighted (M:Vertex→A) :
  chi137FareySum M = ∑ v:Vertex, weighted137 v • M v := by
 unfold chi137FareySum
 calc
   (∑ a:Fin 137, chi137 a.val • -((FareyPath137 a).map (fun e=>M e.idx)).sum) =
   (∑ a:Fin 137, ∑ v:Vertex, (-chi137 a.val *
     ((FareyPath137 a).countP (fun e=>e.idx=v):ℤ)) • M v) := by
       apply Finset.sum_congr rfl
       intro a ha
       rw [list_sum_count]
       rw [←Finset.sum_neg_distrib]
       rw [Finset.smul_sum]
       apply Finset.sum_congr rfl
       intro v hv
       simp only [zsmul_neg,neg_zsmul,mul_zsmul]
   _ = (∑ v:Vertex, (∑ a:Fin 137,
       -chi137 a.val * ((FareyPath137 a).countP (fun e=>e.idx=v):ℤ)) • M v) := by
       rw [Finset.sum_comm]
       apply Finset.sum_congr rfl
       intro v hv
       rw [Finset.sum_smul]
   _ = ∑ v:Vertex, weighted137 v • M v := by
       apply Finset.sum_congr rfl
       intro v hv
       unfold weighted137
       rw [←Finset.sum_neg_distrib]
       congr 1
       apply Finset.sum_congr rfl
       intro a ha
       ring

theorem true_E137_chi137_Farey_vanish
 (M:Vertex→A)
 (hS:∀v:Vertex,M v+M (Sidx v)=0)
 (hU:∀v:Vertex,M v+M (Uidx v)+M (U2idx v)=0) :
 chi137FareySum M = 0 := by
  rw [sum_eq_weighted]
  calc
   (∑ v:Vertex, weighted137 v • M v) =
      ∑ v:Vertex, (∑ r:Fin 96, coef137 r * ((row137 r).count v:ℤ)) • M v := by
        apply Finset.sum_congr rfl
        intro v _
        rw [weighted137_certificate]
   _ = ∑ r:Fin 96, coef137 r • ((row137 r).map M).sum := by
        simp_rw [Finset.sum_smul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro r _
        simp_rw [mul_zsmul]
        rw [←Finset.smul_sum]
        congr 1
        exact vlist_count M (row137 r)
   _ = 0 := by
      apply Finset.sum_eq_zero
      intro r _
      have hr : ((row137 r).map M).sum = 0 := by
        rw [row137_is_S_or_U]
        split_ifs with h
        · simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
            add_zero] using hS ⟨r.val,h⟩
        · simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
            add_zero,add_assoc] using hU ⟨r.val-48,by omega⟩
      rw [hr]
      simp

#print axioms every137PathValid
#print axioms every137EdgeBottomValid
#print axioms weighted137_certificate_all
#print axioms true_E137_chi137_Farey_vanish
end
end E137Farey

/-! ===== LINK: Gamma0(32) period law  ==>  Manin S/U laws + Farey telescoping ===== -/
namespace E137FareyLink
open E34ManinCertificate E137Farey

set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

/-- integer 2x2 matrix [[a,b],[c,d]] -/
structure M4 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq, Repr

/-- action on column vectors (p,q) representing the cusp p/q (q=0 is ∞). -/
def act (g:M4) (x:ℤ×ℤ) : ℤ×ℤ := (g.a*x.1 + g.b*x.2, g.c*x.1 + g.d*x.2)

/-- boundary value at the cusp represented by (p,q): Binf at ∞, B(p/q) otherwise. -/
noncomputable def Bh (B:ℚ→ℂ) (Binf:ℂ) (x:ℤ×ℤ) : ℂ :=
  if x.2 = 0 then Binf else B ((x.1:ℚ)/(x.2:ℚ))

/-- Γ0(32) period law: for every det-1 integer matrix with 32 ∣ c,
 B̂(γx) − B̂(γy) = B̂(x) − B̂(y) for all cusps x,y. -/
def PeriodLawNZ (B : ℚ → ℂ) (Binf : ℂ) : Prop :=
  ∀ γ : M4, γ.a * γ.d - γ.b * γ.c = 1 → 32 ∣ γ.c →
    ∀ x y : ℤ × ℤ, x ≠ (0, 0) → y ≠ (0, 0) → Bh B Binf (act γ x) - Bh B Binf (act γ y) = Bh B Binf x - Bh B Binf y

/-- symbol of a matrix g: B̂(g·∞) − B̂(g·0). -/
noncomputable def Mg (B:ℚ→ℂ) (Binf:ℂ) (g:M4) : ℂ := Bh B Binf (g.a,g.c) - Bh B Binf (g.b,g.d)

/-- fixed SL2(Z) representative of each P1(Z/32) vertex (bottom row = projectiveVertices v). -/
def rep : Vertex → M4 := ![
 ⟨1, 0, 0, 1⟩, ⟨-40, -1, 1, 0⟩, ⟨-39, -40, 1, 1⟩, ⟨-19, -39, 1, 2⟩, ⟨-13, -40, 1, 3⟩, ⟨-9, -37, 1, 4⟩, ⟨-7, -36, 1, 5⟩, ⟨-6, -37, 1, 6⟩, ⟨-5, -36, 1, 7⟩, ⟨-4, -33, 1, 8⟩, ⟨-4, -37, 1, 9⟩, ⟨-3, -31, 1, 10⟩, ⟨-3, -34, 1, 11⟩, ⟨-3, -37, 1, 12⟩, ⟨-3, -40, 1, 13⟩, ⟨-2, -29, 1, 14⟩, ⟨-2, -31, 1, 15⟩, ⟨-2, -33, 1, 16⟩, ⟨-2, -35, 1, 17⟩, ⟨-2, -37, 1, 18⟩, ⟨-2, -39, 1, 19⟩, ⟨-1, -21, 1, 20⟩, ⟨-1, -22, 1, 21⟩, ⟨-1, -23, 1, 22⟩, ⟨-1, -24, 1, 23⟩, ⟨-1, -25, 1, 24⟩, ⟨-1, -26, 1, 25⟩, ⟨-1, -27, 1, 26⟩, ⟨-1, -28, 1, 27⟩, ⟨-1, -29, 1, 28⟩, ⟨-1, -30, 1, 29⟩, ⟨-1, -31, 1, 30⟩, ⟨-1, -32, 1, 31⟩, ⟨-39, -20, 2, 1⟩, ⟨-25, -38, 2, 3⟩, ⟨-15, -38, 2, 5⟩, ⟨-11, -39, 2, 7⟩, ⟨-7, -32, 2, 9⟩, ⟨-7, -39, 2, 11⟩, ⟨-5, -33, 2, 13⟩, ⟨-5, -38, 2, 15⟩, ⟨-39, -10, 4, 1⟩, ⟨-37, -28, 4, 3⟩, ⟨-31, -39, 4, 5⟩, ⟨-21, -37, 4, 7⟩, ⟨-39, -5, 8, 1⟩, ⟨-37, -14, 8, 3⟩, ⟨-31, -2, 16, 1⟩
]

theorem rep_det_and_bottom :
  (List.finRange 48).all (fun v => decide ((rep v).a*(rep v).d - (rep v).b*(rep v).c = 1 ∧
     projectiveVertices v = ((rep v).c.toNat, (rep v).d.toNat))) = true := by
  decide +kernel

/-- the Manin symbol of a vertex. -/
noncomputable def Mv (B:ℚ→ℂ) (Binf:ℂ) (v:Vertex) : ℂ := Mg B Binf (rep v)

/-- γ := h·adj(g); checks γ ∈ Γ0(32), det 1, and γ·g = h columnwise. -/
def gam (g h:M4) : M4 :=
  ⟨h.a*g.d - h.b*g.c, -h.a*g.b + h.b*g.a, h.c*g.d - h.d*g.c, -h.c*g.b + h.d*g.a⟩

def check (g h:M4) : Bool :=
  decide (g.a*g.d - g.b*g.c = 1) &&
  decide ((gam g h).a*(gam g h).d - (gam g h).b*(gam g h).c = 1) &&
  decide ((gam g h).c % 32 = 0) &&
  decide (act (gam g h) (g.a,g.c) = (h.a,h.c)) &&
  decide (act (gam g h) (g.b,g.d) = (h.b,h.d))

theorem transfer {B:ℚ→ℂ} {Binf:ℂ} (hper:PeriodLawNZ B Binf) (g h:M4)
    (H:check g h = true) : Mg B Binf h = Mg B Binf g := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at H
  obtain ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩ := H
  have hx : (g.a,g.c) ≠ ((0:ℤ),(0:ℤ)) := by
    intro h; simp only [Prod.mk.injEq] at h; rw [h.1,h.2] at h0; simp at h0
  have hy : (g.b,g.d) ≠ ((0:ℤ),(0:ℤ)) := by
    intro h; simp only [Prod.mk.injEq] at h; rw [h.1,h.2] at h0; simp at h0
  have := hper (gam g h) h1 (Int.dvd_of_emod_eq_zero h2) (g.a,g.c) (g.b,g.d) hx hy
  rw [h3,h4] at this
  exact this

def Smul (g:M4) : M4 := ⟨g.b, -g.a, g.d, -g.c⟩
def Umul (g:M4) : M4 := ⟨g.b, g.b - g.a, g.d, g.d - g.c⟩
def U2mul (g:M4) : M4 := ⟨g.b - g.a, -g.a, g.d - g.c, -g.c⟩

theorem S_checks : (List.finRange 48).all (fun v => check (Smul (rep v)) (rep (Sidx v))) = true := by
  decide +kernel
theorem U_checks : (List.finRange 48).all (fun v => check (Umul (rep v)) (rep (Uidx v))) = true := by
  decide +kernel
theorem U2_checks : (List.finRange 48).all (fun v => check (U2mul (rep v)) (rep (U2idx v))) = true := by
  decide +kernel

def edgeM (e:FareyEdge) : M4 := ⟨e.a, e.b, e.c, e.d⟩

theorem edge_checks : (List.finRange 137).all (fun a =>
    (FareyPath137 a).all (fun e => check (rep e.idx) (edgeM e))) = true := by
  decide +kernel

theorem Bh_neg (B:ℚ→ℂ) (Binf:ℂ) (p q:ℤ) : Bh B Binf (-p,-q) = Bh B Binf (p,q) := by
  unfold Bh
  simp only [neg_eq_zero, Int.cast_neg, neg_div_neg_eq]

theorem hS_of_period {B:ℚ→ℂ} {Binf:ℂ} (hper:PeriodLawNZ B Binf) (v:Vertex) :
    Mv B Binf v + Mv B Binf (Sidx v) = 0 := by
  have hc := (List.all_eq_true.mp S_checks) v (List.mem_finRange v)
  unfold Mv
  rw [transfer hper _ _ hc]
  simp only [Mg, Smul, Bh_neg]
  ring

theorem hU_of_period {B:ℚ→ℂ} {Binf:ℂ} (hper:PeriodLawNZ B Binf) (v:Vertex) :
    Mv B Binf v + Mv B Binf (Uidx v) + Mv B Binf (U2idx v) = 0 := by
  have hc := (List.all_eq_true.mp U_checks) v (List.mem_finRange v)
  have hc2 := (List.all_eq_true.mp U2_checks) v (List.mem_finRange v)
  unfold Mv
  rw [transfer hper _ _ hc, transfer hper _ _ hc2]
  simp only [Mg, Umul, U2mul, Bh_neg]
  ring

theorem Bh_cuspEq (B:ℚ→ℂ) (Binf:ℂ) (x y:ℤ×ℤ) (h:cuspEq x y = true) :
    Bh B Binf x = Bh B Binf y := by
  unfold cuspEq at h
  unfold Bh
  by_cases hx : x.2 = 0
  · simp only [hx, if_true, decide_eq_true_eq] at h
    simp [hx, h]
  · simp only [hx, if_false, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
    obtain ⟨hy, hxy⟩ := h
    simp only [hx, hy, if_false]
    congr 1
    have hx' : (x.2:ℚ) ≠ 0 := by exact_mod_cast hx
    have hy' : (y.2:ℚ) ≠ 0 := by exact_mod_cast hy
    rw [div_eq_div_iff hx' hy']
    exact_mod_cast hxy

theorem telescope (B:ℚ→ℂ) (Binf:ℂ) (l:List FareyEdge) : ∀ (pos z:ℤ×ℤ),
    pathWalk pos l = some z →
    (l.map (fun e => Mg B Binf (edgeM e))).sum = Bh B Binf z - Bh B Binf pos := by
  induction l with
  | nil =>
    intro pos z h
    simp only [pathWalk, Option.some.injEq] at h
    subst h
    simp
  | cons e t ih =>
    intro pos z h
    simp only [pathWalk] at h
    split_ifs at h with hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hrest := ih (e.a,e.c) z h
    have hb := Bh_cuspEq B Binf pos (e.b,e.d) hc.2
    rw [List.map_cons, List.sum_cons, hrest, hb]
    simp only [Mg, edgeM]
    ring

/-- (2) the Farey sum of the period-law symbol is minus the twisted boundary sum. -/
theorem chi137FareySum_eq_boundary {B:ℚ→ℂ} {Binf:ℂ} (hper:PeriodLawNZ B Binf) :
    chi137FareySum (Mv B Binf) =
      -∑ a:Fin 137, (chi137 a.val) • (B ((a.val:ℚ)/137) - Binf) := by
  unfold chi137FareySum
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hchi : chi137 a.val = 0
  · simp [hchi]
  have hv := (List.all_eq_true.mp every137PathValid) a (List.mem_finRange a)
  have he := (List.all_eq_true.mp edge_checks) a (List.mem_finRange a)
  unfold pathValid137 at hv
  rw [if_neg hchi] at hv
  cases hw : pathWalk (1,0) (FareyPath137 a) with
  | none => rw [hw] at hv; simp at hv
  | some z =>
    rw [hw] at hv
    simp only [decide_eq_true_eq] at hv
    obtain ⟨hz1, hz2⟩ := hv
    have hmap : (FareyPath137 a).map (fun e => Mv B Binf e.idx) =
        (FareyPath137 a).map (fun e => Mg B Binf (edgeM e)) := by
      apply List.map_congr_left
      intro e hmem
      exact (transfer hper _ _ (List.all_eq_true.mp he e hmem)).symm
    rw [hmap, telescope B Binf _ (1,0) z hw]
    have hinf : Bh B Binf (1,0) = Binf := by simp [Bh]
    have hzv : Bh B Binf z = B ((a.val:ℚ)/137) := by
      unfold Bh
      rw [if_neg hz2]
      congr 1
      have hz2' : (z.2:ℚ) ≠ 0 := by exact_mod_cast hz2
      rw [div_eq_div_iff hz2' (by norm_num)]
      exact_mod_cast hz1
    rw [hinf, hzv, smul_neg]

/-- COROLLARY: for ANY boundary function with the Γ0(32) period law,
 the χ137-twisted boundary sum vanishes. -/
theorem chi137_boundary_sum_vanishes (B:ℚ→ℂ) (Binf:ℂ) (hper:PeriodLawNZ B Binf) :
    ∑ a:Fin 137, (chi137 a.val) • (B ((a.val:ℚ)/137) - Binf) = 0 := by
  have h0 := true_E137_chi137_Farey_vanish (Mv B Binf) (hS_of_period hper) (hU_of_period hper)
  rw [chi137FareySum_eq_boundary hper] at h0
  exact neg_eq_zero.mp h0

#print axioms rep_det_and_bottom
#print axioms chi137_boundary_sum_vanishes
end E137FareyLink
