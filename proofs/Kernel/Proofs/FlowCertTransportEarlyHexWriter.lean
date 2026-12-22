import Kernel.Proofs.FlowCertTransportEarlyHexSites
import Kernel.Proofs.ConsoleRunReportPC

namespace Kernel.Proofs.Direct.NetRun.Early.Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.Console.Hex
open X86.Machine Kernel.Spec.Elf Kernel.Spec.PacketFilter Kernel.Spec.Guarantees.Definitions
open _root_.Kernel.Proofs.Direct.Console
open _root_.Kernel.Proofs.Direct.Console.Hex (Written ascii nibble Prepared Output Post hexMac MacSource RouterSource)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.Console.Hex.WordSites.write
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.Console.Hex.MacSites.write

structure Writer (entry mid exit : Addr) (dec : Bool) (src : Fin 32)
    (scratch : List Nat) (disp : Addr) : Prop where
  write : ∀ {x : View} {k v i : Nat}, x.pc = entry → k < 8 →
    (x.regs[src.val].setWidth 32).toNat = v → x.regs[1] = bump (4*k) →
    x.regs[14]+disp = Tx.atByte i → i < 280 →
    DirGuard 10 x (Written mid scratch i (ascii (nibble v k)) x)
  tail : Tail mid entry exit dec
  save : 1 ∉ scratch ∧ 14 ∉ scratch ∧ 15 ∉ scratch
  srcKeep : src.val ∉ 1::14::15::scratch

variable {entry mid exit disp : Addr} {dec : Bool} {src : Fin 32} {scratch : List Nat}
  {d : BitVec 8} {x y : View} {v k i n : Nat}

theorem WordSites.writer (code : WordSites entry d) (tail : Tail (entry+31) entry exit dec) :
    Writer entry (entry+31) exit dec 0 [2,6,7] (d.signExtend 64) :=
  ⟨code.write,tail,by decide,by decide⟩

theorem MacSites.writer (code : MacSites entry) (tail : Tail (entry+33) entry exit false) :
    Writer entry (entry+33) exit false 6 [7,8,9] 0#64 := by
  refine ⟨?_,tail,by decide,by decide⟩
  intro x k v i ip hk val cx ptr hi
  rw [BitVec.add_zero] at ptr
  exact code.write ip hk val cx ptr hi

abbrev PrepareByte (entry body base : Addr) (cost : Nat) (adjust : Bool)
    (mac : MacAddr) (source : Ram → Prop) : Prop :=
  ∀ {x : View} {j : Nat}, x.pc = entry → x.regs[0] = base →
    x.regs[2] = bump j → j < 6 → source x.ram →
    DirGuard cost x (Prepared body (baByte mac.toBytes j)
      (if adjust then base-x.regs[14] else x.regs[15]) x)

structure MacCode (entry body back exit base : Addr) (cost : Nat) (adjust : Bool)
    (mac : MacAddr) (source : Ram → Prop) : Prop where
  prepare : PrepareByte entry body base cost adjust mac source
  writer : Writer body (body+33) back false 6 [7,8,9] 0#64
  finish : ∃ d, MacEnd back entry exit d
  stable : ∀ {m r : Ram} {i : Nat} {bs : List UInt8}, source m → Output i bs m r → source r

early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.Console.Hex.MacCode.run
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.Console.Hex.prepareFirst
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.Console.Hex.prepareSecond

variable {online : Bool} {mac : MacAddr}

theorem firstCode (online : Bool) (mac : MacAddr) :
    MacCode 0x20a1c0 0x20a1d0 0x20a1fc 0x20a205 (if online then 0x62a9c6 else 0x20c3c6)
      3 false (if online then mac else zeroMac) (MacSource online mac) :=
  ⟨fun ip ax dx hj src => prepareFirst ip ax dx hj src,
    ip20a1d0.writer ip20a1f1,⟨0xbb,ip20a1fc⟩,fun src out => src.stable out⟩

theorem secondCode (mac : MacAddr) :
    MacCode 0x20a270 0x20a290 0x20a2bc 0x20a2c5 0x123fd19 5 true
      mac (RouterSource mac) := by
  refine ⟨?_,ip20a290.writer ip20a2b1,⟨0xab,ip20a2bc⟩,fun src out => src.stable out⟩
  intro x j ip ax dx hj src
  have h := prepareSecond ip dx hj src
  rw [ax] at h
  exact h

theorem firstMac (ip : x.pc = 0x20a1c0) (ptr : x.regs[14] = Tx.atByte 131)
    (ax : x.regs[0] = if online then 0x62a9c6 else 0x20c3c6) (dx : x.regs[2] = 0)
    (src : online = true → ∀ j, j < 6 →
      peek x.ram (0x62a9c6+bump j) = some (baByte mac.toBytes j)) :
    DirGuard 204 x (Post 0x20a205 131
      (hexMac (if online then mac else zeroMac)).toUTF8.data.toList (Tx.atByte 143)
      x.regs[15] [1,2,6,7,8,9,14] x) := by
  refine ((firstCode online mac).run ip ptr ax dx src (by decide)).weaken fun y r =>
    ⟨r.pc,r.ptr,r.count,?_,r.frame,r.buffer⟩
  intro j hj keep
  by_cases eq : j = 15
  · subst j
    exact r.count
  · apply r.keep j hj
    simp at keep ⊢
    omega

theorem secondMac (ip : x.pc = 0x20a270) (ptr : x.regs[14] = Tx.atByte 156)
    (ax : x.regs[0] = 0x123fd19) (dx : x.regs[2] = 0) (src : RouterSource mac x.ram) :
    DirGuard 216 x (Post 0x20a2c5 156
      (hexMac mac).toUTF8.data.toList (Tx.atByte 168)
      (0x123fd19 - Tx.atByte 166) [1,2,6,7,8,9,14,15] x) :=
  (secondCode mac).run ip ptr ax dx src (by decide)

end Kernel.Proofs.Direct.NetRun.Early.Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.Console.Hex
