/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Certificate.Tour.Check

/-! # Verified pivot data for the independent certificate

The rows follow the order of the pivot array in tour.jsonl.xz.
The kernel checks every segment of every direction-independent price polynomial.
-/

@[expose] public section
namespace ATSP.Certificate.Tour

structure CheckedPivot where
  row : Pivot
  cuts : List ℕ
  verified : row.check cuts = true

set_option maxHeartbeats 1500000 in
def pivot00 : CheckedPivot :=
  ⟨⟨2705761048, 3543958051, 627475104, 287029736,
    1242578470, 325425710, 323070403, 63516555,
    [⟨true, .third, 240, 234449760⟩,
     ⟨true, .third, 340, 143490888⟩,
     ⟨false, .half, 500, 503244280⟩]⟩,
    [240, 340, 500, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot01 : CheckedPivot :=
  ⟨⟨2723323320, 3630763984, 586886273, 231465021,
    1393358256, 310202680, 201357714, 60272891,
    [⟨true, .third, 380, 207680230⟩,
     ⟨true, .third, 440, 163112844⟩,
     ⟨false, .half, 500, 491576792⟩]⟩,
    [380, 440, 500, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot02 : CheckedPivot :=
  ⟨⟨2936668886, 3328201368, 480219176, 317960461,
    1334324573, 266864915, 209891928, 70472466,
    [⟨true, .third, 280, 231280019⟩,
     ⟨true, .third, 320, 31252274⟩,
     ⟨true, .third, 360, 129265656⟩,
     ⟨false, .third, 400, 236196555⟩,
     ⟨false, .third, 440, 427401726⟩]⟩,
    [280, 320, 360, 400, 440, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot03 : CheckedPivot :=
  ⟨⟨2754285659, 3532460118, 561302301, 288652372,
    1343979417, 295675473, 228483475, 72464699,
    [⟨true, .third, 340, 13175052⟩,
     ⟨true, .third, 380, 377164986⟩,
     ⟨false, .third, 480, 408009854⟩,
     ⟨false, .half, 500, 124346598⟩]⟩,
    [340, 380, 480, 500, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot04 : CheckedPivot :=
  ⟨⟨2758688135, 3477571751, 646175861, 273218932,
    1247926425, 342796030, 292878973, 60078610,
    [⟨true, .third, 250, 388918688⟩,
     ⟨true, .third, 350, 6336393⟩,
     ⟨false, .third, 450, 71755769⟩,
     ⟨false, .third, 475, 174536376⟩,
     ⟨false, .half, 500, 259118056⟩]⟩,
    [250, 350, 450, 475, 500, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot05 : CheckedPivot :=
  ⟨⟨2748997183, 3514300435, 557987853, 307141702,
    1328507329, 292271613, 239131320, 77010555,
    [⟨true, .third, 340, 175086726⟩,
     ⟨true, .third, 380, 63613438⟩,
     ⟨true, .third, 420, 157906381⟩,
     ⟨false, .third, 480, 438407418⟩,
     ⟨false, .half, 500, 99638050⟩]⟩,
    [340, 380, 420, 480, 500, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot06 : CheckedPivot :=
  ⟨⟨3180602772, 3268277348, 548903902, 92357272,
    1454766024, 342367714, 58190642, 21116336,
    [⟨true, .third, 220, 89609329⟩,
     ⟨true, .third, 280, 301093034⟩,
     ⟨false, .third, 380, 533957976⟩,
     ⟨false, .third, 400, 108757653⟩]⟩,
    [220, 280, 380, 400, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot07 : CheckedPivot :=
  ⟨⟨3213022728, 3079688895, 363283588, 289237267,
    1374369504, 223626802, 160580432, 53903043,
    [⟨true, .third, 160, 15388263⟩,
     ⟨true, .third, 220, 338742794⟩,
     ⟨false, .third, 300, 153882633⟩,
     ⟨false, .third, 320, 147887367⟩,
     ⟨false, .third, 360, 586386686⟩]⟩,
    [160, 220, 300, 320, 360, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot08 : CheckedPivot :=
  ⟨⟨2788654015, 3479101159, 539821458, 309362546,
    1330890088, 286111028, 232875424, 75362917,
    [⟨true, .third, 360, 384883670⟩,
     ⟨true, .third, 420, 9705014⟩,
     ⟨false, .third, 460, 223708836⟩,
     ⟨false, .third, 480, 339523848⟩]⟩,
    [360, 420, 460, 480, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot09 : CheckedPivot :=
  ⟨⟨2787393086, 3457244999, 551539272, 316136587,
    1319820380, 292216307, 233677874, 77987067,
    [⟨true, .third, 320, 190906557⟩,
     ⟨true, .third, 380, 115916860⟩,
     ⟨true, .third, 400, 34298661⟩,
     ⟨true, .third, 420, 64314368⟩,
     ⟨false, .third, 460, 411122002⟩,
     ⟨false, .half, 500, 147425983⟩]⟩,
    [320, 380, 400, 420, 460, 500, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot10 : CheckedPivot :=
  ⟨⟨2761700151, 3476895888, 633990768, 279809841,
    1246839236, 336293029, 297399789, 60469344,
    [⟨true, .third, 175, 87228901⟩,
     ⟨true, .third, 225, 48064905⟩,
     ⟨true, .third, 275, 117491990⟩,
     ⟨true, .third, 325, 138854170⟩,
     ⟨false, .third, 450, 92131642⟩,
     ⟨false, .third, 475, 154728145⟩,
     ⟨false, .half, 500, 268102203⟩]⟩,
    [175, 225, 275, 325, 450, 475, 500, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot11 : CheckedPivot :=
  ⟨⟨3215591424, 3063514761, 366965260, 293331006,
    1368728882, 226194117, 160445120, 55253244,
    [⟨true, .third, 180, 77266321⟩,
     ⟨true, .third, 220, 283309844⟩,
     ⟨false, .third, 320, 454185631⟩,
     ⟨false, .third, 360, 435214395⟩]⟩,
    [180, 220, 320, 360, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot12 : CheckedPivot :=
  ⟨⟨2869323104, 3388342840, 597229117, 270683953,
    1269573690, 330089160, 260656581, 53207195,
    [⟨true, .third, 120, 11402292⟩,
     ⟨true, .third, 140, 39908023⟩,
     ⟨true, .third, 200, 45434349⟩,
     ⟨true, .third, 260, 296847292⟩,
     ⟨false, .third, 440, 286908641⟩,
     ⟨false, .third, 460, 280393765⟩]⟩,
    [120, 140, 200, 260, 440, 460, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot13 : CheckedPivot :=
  ⟨⟨3575439784, 2981746714, 370361648, 0,
    1523008844, 269058163, 1, 1,
    [⟨true, .third, 125, 111465708⟩,
     ⟨true, .third, 175, 66879425⟩,
     ⟨true, .third, 200, 44513314⟩,
     ⟨true, .third, 225, 102295255⟩,
     ⟨false, .third, 250, 174248279⟩,
     ⟨false, .third, 275, 367914251⟩,
     ⟨false, .third, 300, 68670755⟩,
     ⟨false, .third, 325, 344397861⟩]⟩,
    [125, 175, 200, 225, 250, 275, 300, 325, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot14 : CheckedPivot :=
  ⟨⟨2800260526, 3444813971, 605385193, 288250528,
    1251161215, 325301917, 292487054, 58940737,
    [⟨true, .third, 160, 53697447⟩,
     ⟨true, .third, 260, 334184615⟩,
     ⟨false, .third, 460, 248983310⟩,
     ⟨false, .third, 480, 296533491⟩]⟩,
    [160, 260, 460, 480, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot15 : CheckedPivot :=
  ⟨⟨3039929543, 3130034268, 447030960, 364889247,
    1301192319, 256639721, 203213729, 78614265,
    [⟨true, .third, 160, 76715390⟩,
     ⟨true, .third, 240, 176278245⟩,
     ⟨true, .third, 280, 166606955⟩,
     ⟨false, .third, 340, 177651297⟩,
     ⟨false, .third, 360, 92609326⟩,
     ⟨false, .third, 380, 279272000⟩,
     ⟨false, .third, 420, 209322737⟩]⟩,
    [160, 240, 280, 340, 360, 380, 420, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot16 : CheckedPivot :=
  ⟨⟨2770526309, 3505581945, 557908904, 294828403,
    1338009686, 295084178, 227745002, 73511285,
    [⟨true, .third, 340, 182107981⟩,
     ⟨true, .third, 400, 212802385⟩,
     ⟨false, .third, 460, 30957676⟩,
     ⟨false, .third, 480, 510936247⟩]⟩,
    [340, 400, 460, 480, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot17 : CheckedPivot :=
  ⟨⟨3211728873, 3290127095, 623484729, 0,
    1497009326, 396511213, 1, 1,
    [⟨true, .third, 200, 21390440⟩,
     ⟨true, .third, 240, 215044473⟩,
     ⟨true, .third, 320, 165061842⟩,
     ⟨false, .third, 380, 456144799⟩,
     ⟨false, .third, 400, 123497212⟩]⟩,
    [200, 240, 320, 380, 400, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot18 : CheckedPivot :=
  ⟨⟨2983229808, 3327004849, 523935276, 248738987,
    1366663182, 299894355, 163999583, 57317697,
    [⟨true, .third, 260, 176255838⟩,
     ⟨true, .third, 320, 10880977⟩,
     ⟨true, .third, 340, 212321058⟩,
     ⟨false, .third, 380, 38860633⟩,
     ⟨false, .third, 400, 267068525⟩,
     ⟨false, .third, 420, 82956029⟩,
     ⟨false, .third, 440, 126549874⟩,
     ⟨false, .third, 460, 114323333⟩]⟩,
    [260, 320, 340, 380, 400, 420, 440, 460, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot19 : CheckedPivot :=
  ⟨⟨3577360145, 2972423778, 375766107, 0,
    1518246899, 273284442, 0, 0,
    [⟨true, .third, 125, 141694053⟩,
     ⟨true, .third, 175, 24513043⟩,
     ⟨true, .third, 200, 86293581⟩,
     ⟨true, .third, 225, 78173497⟩,
     ⟨false, .third, 250, 212554566⟩,
     ⟨false, .third, 275, 52106234⟩,
     ⟨false, .third, 300, 687583655⟩]⟩,
    [125, 175, 200, 225, 250, 275, 300, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot20 : CheckedPivot :=
  ⟨⟨2787072349, 3435480186, 648979631, 274922312,
    1242758046, 347972254, 285055217, 59501890,
    [⟨true, .third, 180, 172032623⟩,
     ⟨true, .third, 280, 164689005⟩,
     ⟨true, .third, 340, 67619396⟩,
     ⟨false, .third, 460, 180259637⟩,
     ⟨false, .third, 480, 333657458⟩]⟩,
    [180, 280, 340, 460, 480, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot21 : CheckedPivot :=
  ⟨⟨2825932104, 3413153943, 632736154, 267468869,
    1257202825, 344419743, 268987573, 55916785,
    [⟨true, .third, 220, 202335317⟩,
     ⟨true, .third, 240, 199798453⟩,
     ⟨false, .third, 460, 504349398⟩,
     ⟨false, .half, 500, 27698837⟩]⟩,
    [220, 240, 460, 500, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot22 : CheckedPivot :=
  ⟨⟨3215485529, 3063420631, 367040607, 293433727,
    1368622996, 226231884, 160487973, 55279392,
    [⟨true, .third, 200, 286573390⟩,
     ⟨true, .third, 260, 74092650⟩,
     ⟨false, .third, 300, 205479637⟩,
     ⟨false, .third, 320, 125383076⟩,
     ⟨false, .third, 360, 558468510⟩]⟩,
    [200, 260, 300, 320, 360, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot23 : CheckedPivot :=
  ⟨⟨3478315622, 3029755961, 482330075, 0,
    1482123062, 337035762, 1, 1,
    [⟨true, .third, 100, 26113780⟩,
     ⟨true, .third, 160, 362793588⟩,
     ⟨false, .third, 280, 219641582⟩,
     ⟨false, .third, 300, 246372132⟩,
     ⟨false, .third, 340, 335518437⟩]⟩,
    [100, 160, 280, 300, 340, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot24 : CheckedPivot :=
  ⟨⟨3042152524, 3140209248, 468365064, 343525379,
    1306961193, 270280482, 191862811, 75894708,
    [⟨true, .third, 160, 79627401⟩,
     ⟨true, .third, 260, 346870397⟩,
     ⟨false, .third, 340, 118909706⟩,
     ⟨false, .third, 360, 172539845⟩,
     ⟨false, .third, 400, 442801248⟩]⟩,
    [160, 260, 340, 360, 400, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot25 : CheckedPivot :=
  ⟨⟨3216370918, 3274508991, 631565410, 0,
    1489903082, 402322605, 1, 1,
    [⟨true, .third, 240, 207650465⟩,
     ⟨true, .third, 280, 200788058⟩,
     ⟨false, .third, 360, 240476741⟩,
     ⟨false, .third, 380, 24923490⟩,
     ⟨false, .third, 400, 311490242⟩]⟩,
    [240, 280, 360, 380, 400, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot26 : CheckedPivot :=
  ⟨⟨2958123282, 3328044510, 553819905, 260469221,
    1294908569, 316531194, 233083543, 47082694,
    [⟨true, .third, 180, 205077137⟩,
     ⟨true, .third, 260, 158499585⟩,
     ⟨true, .third, 320, 22545270⟩,
     ⟨false, .third, 420, 547315904⟩,
     ⟨false, .third, 460, 74499190⟩]⟩,
    [180, 260, 320, 420, 460, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot27 : CheckedPivot :=
  ⟨⟨3048599349, 3327614246, 511512933, 199285009,
    1405836044, 301051610, 131867646, 44680026,
    [⟨true, .third, 260, 145800692⟩,
     ⟨true, .third, 280, 69742718⟩,
     ⟨true, .third, 340, 166659936⟩,
     ⟨false, .third, 400, 357899450⟩,
     ⟨false, .third, 420, 289450342⟩]⟩,
    [260, 280, 340, 400, 420, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot28 : CheckedPivot :=
  ⟨⟨3224704915, 3279150721, 534791376, 55195868,
    1487628193, 339368298, 35151249, 12356924,
    [⟨true, .third, 260, 336741006⟩,
     ⟨true, .third, 320, 37677315⟩,
     ⟨false, .third, 360, 328761713⟩,
     ⟨false, .third, 400, 328472423⟩]⟩,
    [260, 320, 360, 400, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot29 : CheckedPivot :=
  ⟨⟨3508817208, 3015675987, 447574894, 0,
    1494229311, 316421400, 1, 1,
    [⟨true, .third, 100, 92593606⟩,
     ⟨true, .third, 180, 125001368⟩,
     ⟨true, .third, 220, 152779449⟩,
     ⟨false, .third, 300, 729878609⟩,
     ⟨false, .third, 320, 117028170⟩]⟩,
    [100, 180, 220, 300, 320, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot30 : CheckedPivot :=
  ⟨⟨3477220400, 3034420940, 479791152, 0,
    1484405117, 335059207, 0, 0,
    [⟨true, .third, 100, 3275068⟩,
     ⟨true, .third, 160, 383061830⟩,
     ⟨false, .third, 280, 247949652⟩,
     ⟨false, .third, 300, 137669586⟩,
     ⟨false, .third, 320, 173505403⟩,
     ⟨false, .third, 340, 158849560⟩,
     ⟨false, .third, 360, 84792086⟩]⟩,
    [100, 160, 280, 300, 320, 340, 360, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot31 : CheckedPivot :=
  ⟨⟨2767784846, 3466094255, 598234274, 307210827,
    1235450583, 316547996, 316547996, 63114329,
    [⟨true, .third, 220, 278958309⟩,
     ⟨true, .third, 320, 104234522⟩,
     ⟨false, .third, 440, 1384854⟩,
     ⟨false, .third, 480, 544437213⟩]⟩,
    [220, 320, 440, 480, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot32 : CheckedPivot :=
  ⟨⟨2742587895, 3511605377, 617955521, 286448528,
    1235992907, 324810798, 324810798, 58866273,
    [⟨true, .third, 200, 76295858⟩,
     ⟨true, .third, 260, 297553848⟩,
     ⟨false, .third, 420, 239959630⟩,
     ⟨false, .third, 480, 283112568⟩]⟩,
    [200, 260, 420, 480, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot33 : CheckedPivot :=
  ⟨⟨3529101688, 2999863409, 429769226, 0,
    1498582980, 306409576, 0, 0,
    [⟨true, .third, 100, 11058549⟩,
     ⟨true, .third, 160, 351240978⟩,
     ⟨false, .third, 260, 139686937⟩,
     ⟨false, .third, 280, 246721368⟩,
     ⟨false, .third, 320, 487565289⟩]⟩,
    [100, 160, 260, 280, 320, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot34 : CheckedPivot :=
  ⟨⟨3363123458, 3188694594, 508418658, 0,
    1511767727, 339522803, 1, 1,
    [⟨true, .third, 200, 202271055⟩,
     ⟨true, .third, 240, 5791709⟩,
     ⟨true, .third, 280, 161185022⟩,
     ⟨false, .third, 320, 196707504⟩,
     ⟨false, .third, 360, 522517472⟩]⟩,
    [200, 240, 280, 320, 360, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot35 : CheckedPivot :=
  ⟨⟨3177690755, 3280521124, 542418033, 91835227,
    1460215938, 337914393, 58408638, 20859645,
    [⟨true, .third, 200, 36760680⟩,
     ⟨true, .third, 260, 236683082⟩,
     ⟨true, .third, 320, 72733026⟩,
     ⟨true, .third, 340, 38836062⟩,
     ⟨false, .third, 360, 222640763⟩,
     ⟨false, .third, 400, 422482638⟩]⟩,
    [200, 260, 320, 340, 360, 400, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot36 : CheckedPivot :=
  ⟨⟨3504010114, 3014613186, 456170076, 0,
    1490022335, 321969267, 1, 1,
    [⟨true, .third, 100, 109000949⟩,
     ⟨true, .third, 200, 262489327⟩,
     ⟨true, .third, 260, 4630201⟩,
     ⟨false, .third, 300, 736675749⟩,
     ⟨false, .third, 320, 77076208⟩,
     ⟨false, .third, 360, 23342591⟩]⟩,
    [100, 200, 260, 300, 320, 360, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot37 : CheckedPivot :=
  ⟨⟨3012270226, 3323088074, 508477347, 245403468,
    1329980020, 296428036, 212796804, 41499832,
    [⟨true, .third, 220, 312083685⟩,
     ⟨true, .third, 260, 52982502⟩,
     ⟨false, .third, 380, 143563830⟩,
     ⟨false, .third, 400, 200029997⟩,
     ⟨false, .third, 440, 321396182⟩]⟩,
    [220, 260, 380, 400, 440, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot38 : CheckedPivot :=
  ⟨⟨3209518909, 3233243743, 631332795, 33714616,
    1448780635, 400607055, 28975613, 6369327,
    [⟨true, .third, 140, 24950874⟩,
     ⟨true, .third, 160, 28515285⟩,
     ⟨true, .third, 180, 26642454⟩,
     ⟨true, .third, 260, 340592538⟩,
     ⟨false, .third, 360, 94780820⟩,
     ⟨false, .third, 380, 491975337⟩]⟩,
    [140, 160, 180, 260, 360, 380, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot39 : CheckedPivot :=
  ⟨⟨3253278406, 3167683595, 630470749, 34609924,
    1431074586, 406180248, 28621493, 6400293,
    [⟨true, .third, 100, 47621485⟩,
     ⟨true, .third, 160, 115951424⟩,
     ⟨true, .third, 260, 272477036⟩,
     ⟨false, .third, 360, 569845885⟩,
     ⟨false, .third, 380, 35784879⟩]⟩,
    [100, 160, 260, 360, 380, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot40 : CheckedPivot :=
  ⟨⟨3527536439, 3006972191, 425813966, 0,
    1502134176, 303294992, 1, 1,
    [⟨true, .third, 140, 133280224⟩,
     ⟨true, .third, 180, 224923363⟩,
     ⟨false, .third, 280, 539518229⟩,
     ⟨false, .third, 320, 111882276⟩,
     ⟨false, .third, 340, 224644146⟩]⟩,
    [140, 180, 280, 320, 340, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot41 : CheckedPivot :=
  ⟨⟨3167729032, 3252164998, 633057367, 59932195,
    1429603666, 395572581, 52467701, 11432419,
    [⟨true, .third, 180, 151964184⟩,
     ⟨true, .third, 280, 267086372⟩,
     ⟨false, .third, 360, 72477302⟩,
     ⟨false, .third, 380, 392143890⟩,
     ⟨false, .third, 420, 114368293⟩]⟩,
    [180, 280, 360, 380, 420, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot42 : CheckedPivot :=
  ⟨⟨3369645785, 3185527445, 501972756, 0,
    1513458498, 336012693, 1, 1,
    [⟨true, .third, 160, 20493462⟩,
     ⟨true, .third, 180, 69165436⟩,
     ⟨true, .third, 220, 39484115⟩,
     ⟨true, .third, 260, 237477041⟩,
     ⟨false, .third, 320, 223669815⟩,
     ⟨false, .third, 360, 503092956⟩]⟩,
    [160, 180, 220, 260, 320, 360, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot43 : CheckedPivot :=
  ⟨⟨2989659627, 3230812387, 515758578, 306377426,
    1320369606, 293959559, 184851746, 70822705,
    [⟨true, .third, 200, 90198000⟩,
     ⟨true, .third, 220, 7594784⟩,
     ⟨true, .third, 280, 193322401⟩,
     ⟨true, .third, 320, 136088383⟩,
     ⟨false, .third, 400, 593634630⟩,
     ⟨false, .third, 440, 66550172⟩]⟩,
    [200, 220, 280, 320, 400, 440, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot44 : CheckedPivot :=
  ⟨⟨3304367722, 3242562863, 541879166, 0,
    1512953931, 354725925, 1, 1,
    [⟨true, .third, 200, 61140484⟩,
     ⟨true, .third, 260, 313946864⟩,
     ⟨false, .third, 340, 250531875⟩,
     ⟨false, .third, 380, 417891172⟩]⟩,
    [200, 260, 340, 380, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot45 : CheckedPivot :=
  ⟨⟨2746963871, 3508269051, 617690005, 285083043,
    1237965014, 325329055, 321870904, 58476058,
    [⟨true, .third, 180, 51581876⟩,
     ⟨true, .third, 260, 322864332⟩,
     ⟨false, .third, 360, 140358845⟩,
     ⟨false, .third, 400, 12042830⟩,
     ⟨false, .half, 500, 371505118⟩]⟩,
    [180, 260, 360, 400, 500, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot46 : CheckedPivot :=
  ⟨⟨3517828261, 3008654015, 439722180, 0,
    1496165015, 311972153, 1, 1,
    [⟨true, .third, 100, 93689507⟩,
     ⟨true, .third, 160, 71801725⟩,
     ⟨true, .third, 200, 103926617⟩,
     ⟨true, .third, 240, 97307984⟩,
     ⟨false, .third, 280, 401183847⟩,
     ⟨false, .third, 320, 457748700⟩]⟩,
    [100, 160, 200, 240, 280, 320, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot47 : CheckedPivot :=
  ⟨⟨3324432340, 3135444535, 611211699, 0,
    1458344181, 403738850, 1, 1,
    [⟨true, .third, 160, 254919796⟩,
     ⟨true, .third, 260, 177533429⟩,
     ⟨false, .third, 320, 181353769⟩,
     ⟨false, .third, 360, 453021403⟩]⟩,
    [160, 260, 320, 360, 1000], by decide +kernel⟩

set_option maxHeartbeats 1500000 in
def pivot48 : CheckedPivot :=
  ⟨⟨3024616915, 3204040680, 505324084, 298353429,
    1326716047, 291877531, 175898248, 67999016,
    [⟨true, .third, 180, 17999132⟩,
     ⟨true, .third, 260, 406957654⟩,
     ⟨false, .third, 360, 166340459⟩,
     ⟨false, .third, 400, 347602531⟩,
     ⟨false, .third, 420, 166274278⟩]⟩,
    [180, 260, 360, 400, 420, 1000], by decide +kernel⟩

def pivots : List CheckedPivot :=
  [pivot00, pivot01, pivot02, pivot03, pivot04, pivot05, pivot06,
   pivot07, pivot08, pivot09, pivot10, pivot11, pivot12, pivot13,
   pivot14, pivot15, pivot16, pivot17, pivot18, pivot19, pivot20,
   pivot21, pivot22, pivot23, pivot24, pivot25, pivot26, pivot27,
   pivot28, pivot29, pivot30, pivot31, pivot32, pivot33, pivot34,
   pivot35, pivot36, pivot37, pivot38, pivot39, pivot40, pivot41,
   pivot42, pivot43, pivot44, pivot45, pivot46, pivot47, pivot48]

end ATSP.Certificate.Tour
