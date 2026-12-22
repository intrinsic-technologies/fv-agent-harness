import Kernel.Proofs.IngressRunCompare

namespace Kernel.Proofs.Direct.IngressFilter
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {D : Addr → Prop} {x : View} {p : Addr}

namespace Header

theorem version (src : Header D p x) (ip : x.pc = 0x2075b6) :
    Leaf D [0x2075b6,0x2075ba,0x2075bd] x
      (Tests x 0x2075c0 (low32 x.regs[8] ||| (octet x.ram p 14 ^^^ 0x45))) := by
  refine (src.loadByte ip 14 0x2075ba ip2075b6 rfl (by decide) rfl).bind fun _ h => ?_
  exact h.immediate D 0x2075c0 (fun af v => xorSpec af v 0x45)
    (code := 0x83 :: 0xf0 :: immBytes 8 0x45) ip2075ba ip2075bd rfl rfl (fun _ => rfl)

theorem flags (src : Header D p x) (ip : x.pc = 0x2075c0) :
    Leaf D [0x2075c0,0x2075c4,0x2075c7,0x2075cb,0x2075cd,0x2075d2] x
      (Tests x 0x2075d5 (low32 x.regs[8] ||| (two x.ram p 20 &&& 0x3fff))) := by
  refine (src.loadTwo ip 20 0x2075cd ip2075c0 ip2075c4 ip2075c7 ip2075cb
    rfl rfl (by decide) rfl rfl rfl rfl).bind fun _ h => ?_
  exact h.immediate D 0x2075d5 (fun af v => andSpec af v 0x3fff)
    (code := 0x25 :: immBytes 32 0x3fff) ip2075cd ip2075d2 rfl rfl (fun _ => rfl)

theorem protocol (src : Header D p x) (ip : x.pc = 0x2075d5) :
    Leaf D [0x2075d5,0x2075d9,0x2075dc] x
      (Tests x 0x2075df (low32 x.regs[8] ||| (octet x.ram p 23 ^^^ 6))) := by
  refine (src.loadByte ip 23 0x2075d9 ip2075d5 rfl (by decide) rfl).bind fun _ h => ?_
  exact h.immediate D 0x2075df (fun af v => xorSpec af v 6)
    (code := 0x83 :: 0xf0 :: immBytes 8 6) ip2075d9 ip2075dc rfl rfl (fun _ => rfl)

theorem provider (src : Header D p x) (ip : x.pc = 0x2075df) :
    Leaf D [0x2075df,0x2075e3,0x2075e6,0x2075ea,0x2075ec,0x2075ef,0x2075f3,
      0x2075f5,0x2075f8,0x2075fc,0x2075fe,0x207601,0x207603] x
      (Tests x 0x207606 (low32 x.regs[8] ||| (four x.ram p 26 ^^^ cfgField x.ram 16 32))) := by
  refine (src.loadTwo ip 26 0x2075ec ip2075df ip2075e3 ip2075e6 ip2075ea
    rfl rfl (by decide) rfl rfl rfl rfl).bind fun _ h => ?_
  refine (h.more src 28 0x2075f5 ip2075ec ip2075ef ip2075f3
    rfl (by decide) rfl rfl rfl).bind fun _ h => ?_
  refine (h.more src 29 0x2075fe ip2075f5 ip2075f8 ip2075fc
    rfl (by decide) rfl rfl rfl).bind fun _ h => ?_
  exact h.config src 16 0x207606 ip2075fe ip207601 ip207603 rfl (by decide) rfl rfl rfl

theorem host (src : Header D p x) (ip : x.pc = 0x207606) :
    Leaf D [0x207606,0x20760a,0x20760d,0x207611,0x207613,0x207616,0x20761a,
      0x20761c,0x20761f,0x207623,0x207625,0x207628,0x20762a] x
      (Tests x 0x20762d (low32 x.regs[8] ||| (four x.ram p 30 ^^^ cfgField x.ram 12 32))) := by
  refine (src.loadTwo ip 30 0x207613 ip207606 ip20760a ip20760d ip207611
    rfl rfl (by decide) rfl rfl rfl rfl).bind fun _ h => ?_
  refine (h.more src 32 0x20761c ip207613 ip207616 ip20761a
    rfl (by decide) rfl rfl rfl).bind fun _ h => ?_
  refine (h.more src 33 0x207625 ip20761c ip20761f ip207623
    rfl (by decide) rfl rfl rfl).bind fun _ h => ?_
  exact h.config src 12 0x20762d ip207625 ip207628 ip20762a rfl (by decide) rfl rfl rfl

theorem port (src : Header D p x) (ip : x.pc = 0x20762d) :
    Leaf D [0x20762d,0x207631,0x207634,0x207638,0x20763a,0x20763e,0x207640] x
      (Tests x 0x207643 (low32 x.regs[8] ||| (two x.ram p 34 ^^^ cfgField x.ram 20 16))) := by
  refine (src.loadTwo ip 34 0x20763a ip20762d ip207631 ip207634 ip207638
    rfl rfl (by decide) rfl rfl rfl rfl).bind fun _ h => ?_
  exact h.config src 20 0x207643 ip20763a ip20763e ip207640 rfl (by decide) rfl rfl rfl

end Header

def headerPCs : List Addr :=
  macPCs ++ [0x2075a1,0x2075a5,0x2075a8,0x2075ac,0x2075ae,0x2075b3,
    0x2075b6,0x2075ba,0x2075bd,0x2075c0,0x2075c4,0x2075c7,0x2075cb,0x2075cd,0x2075d2,
    0x2075d5,0x2075d9,0x2075dc,0x2075df,0x2075e3,0x2075e6,0x2075ea,0x2075ec,0x2075ef,
    0x2075f3,0x2075f5,0x2075f8,0x2075fc,0x2075fe,0x207601,0x207603,0x207606,0x20760a,
    0x20760d,0x207611,0x207613,0x207616,0x20761a,0x20761c,0x20761f,0x207623,0x207625,
    0x207628,0x20762a,0x20762d,0x207631,0x207634,0x207638,0x20763a,0x20763e,0x207640]

def headerDiff (m : Ram) (p : Addr) :=
  macDiff m p ||| (two m p 12 ^^^ 0x800) ||| (octet m p 14 ^^^ 0x45) |||
    (two m p 20 &&& 0x3fff) ||| (octet m p 23 ^^^ 6) |||
    (four m p 26 ^^^ cfgField m 16 32) ||| (four m p 30 ^^^ cfgField m 12 32) |||
    (two m p 34 ^^^ cfgField m 20 16)

theorem headerFields (src : Header D p x) (ip : x.pc = 0x207570) :
    Leaf D headerPCs x (Tests x 0x207643 (headerDiff x.ram p)) := by
  refine (macFields src ip).bind fun _ h => ?_
  refine (h.extend (fun m => two m p 12 ^^^ 0x800)
    ((h.header src).etherType h.ip)).bind fun _ h => ?_
  refine (h.extend (fun m => octet m p 14 ^^^ 0x45)
    ((h.header src).version h.ip)).bind fun _ h => ?_
  refine (h.extend (fun m => two m p 20 &&& 0x3fff)
    ((h.header src).flags h.ip)).bind fun _ h => ?_
  refine (h.extend (fun m => octet m p 23 ^^^ 6)
    ((h.header src).protocol h.ip)).bind fun _ h => ?_
  refine (h.extend (fun m => four m p 26 ^^^ cfgField m 16 32)
    ((h.header src).provider h.ip)).bind fun _ h => ?_
  refine (h.extend (fun m => four m p 30 ^^^ cfgField m 12 32)
    ((h.header src).host h.ip)).bind fun _ h => ?_
  exact h.extend (fun m => two m p 34 ^^^ cfgField m 20 16) ((h.header src).port h.ip)

end Kernel.Proofs.Direct.IngressFilter
