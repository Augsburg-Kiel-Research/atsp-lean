/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Certificate.Tour.Keys
public import ATSP.Certificate.Tour.Replay.Block001
public import ATSP.Certificate.Tour.Replay.Block005
public import ATSP.Certificate.Tour.Replay.Block009
public import ATSP.Certificate.Tour.Replay.Block013
public import ATSP.Certificate.Tour.Replay.Block017
public import ATSP.Certificate.Tour.Replay.Block021
public import ATSP.Certificate.Tour.Replay.Block025
public import ATSP.Certificate.Tour.Replay.Block029
public import ATSP.Certificate.Tour.Replay.Block033
public import ATSP.Certificate.Tour.Replay.Block037
public import ATSP.Certificate.Tour.Replay.Block041
public import ATSP.Certificate.Tour.Replay.Block045
public import ATSP.Certificate.Tour.Replay.Block049
public import ATSP.Certificate.Tour.Replay.Block053
public import ATSP.Certificate.Tour.Replay.Block057
public import ATSP.Certificate.Tour.Replay.Block061
public import ATSP.Certificate.Tour.Replay.Block065
public import ATSP.Certificate.Tour.Replay.Block069
public import ATSP.Certificate.Tour.Replay.Block073
public import ATSP.Certificate.Tour.Replay.Block077
public import ATSP.Certificate.Tour.Replay.Block081
public import ATSP.Certificate.Tour.Replay.Block085
public import ATSP.Certificate.Tour.Replay.Block089
public import ATSP.Certificate.Tour.Replay.Block093
public import ATSP.Certificate.Tour.Replay.Block097
public import ATSP.Certificate.Tour.Replay.Block101
public import ATSP.Certificate.Tour.Replay.Block105
public import ATSP.Certificate.Tour.Replay.Block109
public import ATSP.Certificate.Tour.Replay.Block113
public import ATSP.Certificate.Tour.Replay.Block117
public import ATSP.Certificate.Tour.Replay.Block121
public import ATSP.Certificate.Tour.Replay.Block125
public import ATSP.Certificate.Tour.Replay.Block129
public import ATSP.Certificate.Tour.Replay.Block133
public import ATSP.Certificate.Tour.Replay.Block137
public import ATSP.Certificate.Tour.Replay.Block141
public import ATSP.Certificate.Tour.Replay.Block145
public import ATSP.Certificate.Tour.Replay.Block149
public import ATSP.Certificate.Tour.Replay.Block153
public import ATSP.Certificate.Tour.Replay.Block157
public import ATSP.Certificate.Tour.Replay.Block161
public import ATSP.Certificate.Tour.Replay.Block165
public import ATSP.Certificate.Tour.Replay.Block169
public import ATSP.Certificate.Tour.Replay.Block173
public import ATSP.Certificate.Tour.Replay.Block177
public import ATSP.Certificate.Tour.Replay.Block181
public import ATSP.Certificate.Tour.Replay.Block185
public import ATSP.Certificate.Tour.Replay.Block189
public import ATSP.Certificate.Tour.Replay.Block193
public import ATSP.Certificate.Tour.Replay.Block197
public import ATSP.Certificate.Tour.Replay.Block201
public import ATSP.Certificate.Tour.Replay.Block205
public import ATSP.Certificate.Tour.Replay.Block209
public import ATSP.Certificate.Tour.Replay.Block213
public import ATSP.Certificate.Tour.Replay.Block217
public import ATSP.Certificate.Tour.Replay.Block221
public import ATSP.Certificate.Tour.Replay.Block225
public import ATSP.Certificate.Tour.Replay.Block229
public import ATSP.Certificate.Tour.Replay.Block233
public import ATSP.Certificate.Tour.Replay.Block237
public import ATSP.Certificate.Tour.Replay.Block241
public import ATSP.Certificate.Tour.Replay.Block245
public import ATSP.Certificate.Tour.Replay.Block249
public import ATSP.Certificate.Tour.Replay.Block253
public import ATSP.Certificate.Tour.Replay.Block257
public import ATSP.Certificate.Tour.Replay.Block261
public import ATSP.Certificate.Tour.Replay.Block265
public import ATSP.Certificate.Tour.Replay.Block269
public import ATSP.Certificate.Tour.Replay.Block273
public import ATSP.Certificate.Tour.Replay.Block277

@[expose] public section
namespace ATSP.Certificate.Tour.Table.Replay

private def Every (P : ℕ → Prop) : ℕ → Prop
  | 0 => True
  | n+1 => P n ∧ Every P n

private theorem from_every {P : ℕ → Prop} {n : ℕ} (h : Every P n) :
    ∀ i, i < n → P i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [Every] at h
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hlt
    · exact h.1
    · exact ih h.2 _ hlt

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem all_excluded : ∀ s ∈ Scales.rows, Excluded s := by
  have check : Every (fun i => ∀ h : i < Scales.rows.length, Excluded (Scales.rows[i]'h)) 279 :=
    ⟨(fun _ => excluded279),
    (fun _ => excluded278),
    (fun _ => excluded277),
    (fun _ => excluded276),
    (fun _ => excluded275),
    (fun _ => excluded274),
    (fun _ => excluded273),
    (fun _ => excluded272),
    (fun _ => excluded271),
    (fun _ => excluded270),
    (fun _ => excluded269),
    (fun _ => excluded268),
    (fun _ => excluded267),
    (fun _ => excluded266),
    (fun _ => excluded265),
    (fun _ => excluded264),
    (fun _ => excluded263),
    (fun _ => excluded262),
    (fun _ => excluded261),
    (fun _ => excluded260),
    (fun _ => excluded259),
    (fun _ => excluded258),
    (fun _ => excluded257),
    (fun _ => excluded256),
    (fun _ => excluded255),
    (fun _ => excluded254),
    (fun _ => excluded253),
    (fun _ => excluded252),
    (fun _ => excluded251),
    (fun _ => excluded250),
    (fun _ => excluded249),
    (fun _ => excluded248),
    (fun _ => excluded247),
    (fun _ => excluded246),
    (fun _ => excluded245),
    (fun _ => excluded244),
    (fun _ => excluded243),
    (fun _ => excluded242),
    (fun _ => excluded241),
    (fun _ => excluded240),
    (fun _ => excluded239),
    (fun _ => excluded238),
    (fun _ => excluded237),
    (fun _ => excluded236),
    (fun _ => excluded235),
    (fun _ => excluded234),
    (fun _ => excluded233),
    (fun _ => excluded232),
    (fun _ => excluded231),
    (fun _ => excluded230),
    (fun _ => excluded229),
    (fun _ => excluded228),
    (fun _ => excluded227),
    (fun _ => excluded226),
    (fun _ => excluded225),
    (fun _ => excluded224),
    (fun _ => excluded223),
    (fun _ => excluded222),
    (fun _ => excluded221),
    (fun _ => excluded220),
    (fun _ => excluded219),
    (fun _ => excluded218),
    (fun _ => excluded217),
    (fun _ => excluded216),
    (fun _ => excluded215),
    (fun _ => excluded214),
    (fun _ => excluded213),
    (fun _ => excluded212),
    (fun _ => excluded211),
    (fun _ => excluded210),
    (fun _ => excluded209),
    (fun _ => excluded208),
    (fun _ => excluded207),
    (fun _ => excluded206),
    (fun _ => excluded205),
    (fun _ => excluded204),
    (fun _ => excluded203),
    (fun _ => excluded202),
    (fun _ => excluded201),
    (fun _ => excluded200),
    (fun _ => excluded199),
    (fun _ => excluded198),
    (fun _ => excluded197),
    (fun _ => excluded196),
    (fun _ => excluded195),
    (fun _ => excluded194),
    (fun _ => excluded193),
    (fun _ => excluded192),
    (fun _ => excluded191),
    (fun _ => excluded190),
    (fun _ => excluded189),
    (fun _ => excluded188),
    (fun _ => excluded187),
    (fun _ => excluded186),
    (fun _ => excluded185),
    (fun _ => excluded184),
    (fun _ => excluded183),
    (fun _ => excluded182),
    (fun _ => excluded181),
    (fun _ => excluded180),
    (fun _ => excluded179),
    (fun _ => excluded178),
    (fun _ => excluded177),
    (fun _ => excluded176),
    (fun _ => excluded175),
    (fun _ => excluded174),
    (fun _ => excluded173),
    (fun _ => excluded172),
    (fun _ => excluded171),
    (fun _ => excluded170),
    (fun _ => excluded169),
    (fun _ => excluded168),
    (fun _ => excluded167),
    (fun _ => excluded166),
    (fun _ => excluded165),
    (fun _ => excluded164),
    (fun _ => excluded163),
    (fun _ => excluded162),
    (fun _ => excluded161),
    (fun _ => excluded160),
    (fun _ => excluded159),
    (fun _ => excluded158),
    (fun _ => excluded157),
    (fun _ => excluded156),
    (fun _ => excluded155),
    (fun _ => excluded154),
    (fun _ => excluded153),
    (fun _ => excluded152),
    (fun _ => excluded151),
    (fun _ => excluded150),
    (fun _ => excluded149),
    (fun _ => excluded148),
    (fun _ => excluded147),
    (fun _ => excluded146),
    (fun _ => excluded145),
    (fun _ => excluded144),
    (fun _ => excluded143),
    (fun _ => excluded142),
    (fun _ => excluded141),
    (fun _ => excluded140),
    (fun _ => excluded139),
    (fun _ => excluded138),
    (fun _ => excluded137),
    (fun _ => excluded136),
    (fun _ => excluded135),
    (fun _ => excluded134),
    (fun _ => excluded133),
    (fun _ => excluded132),
    (fun _ => excluded131),
    (fun _ => excluded130),
    (fun _ => excluded129),
    (fun _ => excluded128),
    (fun _ => excluded127),
    (fun _ => excluded126),
    (fun _ => excluded125),
    (fun _ => excluded124),
    (fun _ => excluded123),
    (fun _ => excluded122),
    (fun _ => excluded121),
    (fun _ => excluded120),
    (fun _ => excluded119),
    (fun _ => excluded118),
    (fun _ => excluded117),
    (fun _ => excluded116),
    (fun _ => excluded115),
    (fun _ => excluded114),
    (fun _ => excluded113),
    (fun _ => excluded112),
    (fun _ => excluded111),
    (fun _ => excluded110),
    (fun _ => excluded109),
    (fun _ => excluded108),
    (fun _ => excluded107),
    (fun _ => excluded106),
    (fun _ => excluded105),
    (fun _ => excluded104),
    (fun _ => excluded103),
    (fun _ => excluded102),
    (fun _ => excluded101),
    (fun _ => excluded100),
    (fun _ => excluded099),
    (fun _ => excluded098),
    (fun _ => excluded097),
    (fun _ => excluded096),
    (fun _ => excluded095),
    (fun _ => excluded094),
    (fun _ => excluded093),
    (fun _ => excluded092),
    (fun _ => excluded091),
    (fun _ => excluded090),
    (fun _ => excluded089),
    (fun _ => excluded088),
    (fun _ => excluded087),
    (fun _ => excluded086),
    (fun _ => excluded085),
    (fun _ => excluded084),
    (fun _ => excluded083),
    (fun _ => excluded082),
    (fun _ => excluded081),
    (fun _ => excluded080),
    (fun _ => excluded079),
    (fun _ => excluded078),
    (fun _ => excluded077),
    (fun _ => excluded076),
    (fun _ => excluded075),
    (fun _ => excluded074),
    (fun _ => excluded073),
    (fun _ => excluded072),
    (fun _ => excluded071),
    (fun _ => excluded070),
    (fun _ => excluded069),
    (fun _ => excluded068),
    (fun _ => excluded067),
    (fun _ => excluded066),
    (fun _ => excluded065),
    (fun _ => excluded064),
    (fun _ => excluded063),
    (fun _ => excluded062),
    (fun _ => excluded061),
    (fun _ => excluded060),
    (fun _ => excluded059),
    (fun _ => excluded058),
    (fun _ => excluded057),
    (fun _ => excluded056),
    (fun _ => excluded055),
    (fun _ => excluded054),
    (fun _ => excluded053),
    (fun _ => excluded052),
    (fun _ => excluded051),
    (fun _ => excluded050),
    (fun _ => excluded049),
    (fun _ => excluded048),
    (fun _ => excluded047),
    (fun _ => excluded046),
    (fun _ => excluded045),
    (fun _ => excluded044),
    (fun _ => excluded043),
    (fun _ => excluded042),
    (fun _ => excluded041),
    (fun _ => excluded040),
    (fun _ => excluded039),
    (fun _ => excluded038),
    (fun _ => excluded037),
    (fun _ => excluded036),
    (fun _ => excluded035),
    (fun _ => excluded034),
    (fun _ => excluded033),
    (fun _ => excluded032),
    (fun _ => excluded031),
    (fun _ => excluded030),
    (fun _ => excluded029),
    (fun _ => excluded028),
    (fun _ => excluded027),
    (fun _ => excluded026),
    (fun _ => excluded025),
    (fun _ => excluded024),
    (fun _ => excluded023),
    (fun _ => excluded022),
    (fun _ => excluded021),
    (fun _ => excluded020),
    (fun _ => excluded019),
    (fun _ => excluded018),
    (fun _ => excluded017),
    (fun _ => excluded016),
    (fun _ => excluded015),
    (fun _ => excluded014),
    (fun _ => excluded013),
    (fun _ => excluded012),
    (fun _ => excluded011),
    (fun _ => excluded010),
    (fun _ => excluded009),
    (fun _ => excluded008),
    (fun _ => excluded007),
    (fun _ => excluded006),
    (fun _ => excluded005),
    (fun _ => excluded004),
    (fun _ => excluded003),
    (fun _ => excluded002),
    (fun _ => excluded001), True.intro⟩
  intro s hs
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hs
  exact from_every check i (by rwa [Scales.rows_length] at hi) hi

end ATSP.Certificate.Tour.Table.Replay
