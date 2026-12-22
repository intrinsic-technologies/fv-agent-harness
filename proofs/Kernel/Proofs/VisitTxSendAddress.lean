import Kernel.Proofs.VisitTxSendHeader
import Kernel.Proofs.HighCopyIngressNetRxRouteShadow

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Mac
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PacketFilter
open Direct.SlotModel.EgressRun.Filter
open Direct.IngressFilter (cfgPtr LoadAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

abbrev PacketRun (w : InitialWorld) :=
  StackOnly.RxRoute.HighCert.Checked w EgressRun.Payload (fun _ _ => False) False

def ByteReads (w : InitialWorld) : Prop :=
  ∀ {x : View} {f : ByteArray} {pc : Addr} {code : List UInt8} {len : Nat}
    {dst : BitVec 5} {am : AddrMode} {n : Nat} {Q : View → Prop},
    Packet x.ram f → LoadAt pc code len 8 dst am → (pc ≠ 0x205b90 ∧ pc ≠ 0x202310) →
    x.pc = pc → ∀ i, i < f.size → x.ea am len = buf + bump i →
    PacketRun w n ⟨pc + bump len,x.put dst ((PacketFilter.byteAt f i).toBitVec.setWidth 64),
      x.flags,x.ram⟩ Q → PacketRun w (n+1) x Q

variable {w : InitialWorld} {s : Side} {x : View} {f : ByteArray}
  {cfg : FilterConfig} {n k : Nat}

theorem nextHopFirst (read8 : ByteReads w) (ip : x.pc = 0x206533) (packet : Packet x.ram f)
    (lo : 54 ≤ f.size) (si : x.regs[6] = buf) (di : x.regs[7] = cfgPtr) :
    PacketRun w 3 x (Probe f 0 0x20653e x) := by
  refine read8 packet ip206533 (by decide) ip 0 (by omega) ?_ ?_
  · change x.regs[6] + 0 = buf + 0
    rw [si]
  apply StackOnly.RxRoute.HighCert.Checked.ofDirect
  refine compareAt (pc' := 0x206538) (f := f) (i := 0) (.fixed ip206536 rfl rfl rfl) rfl rfl (by decide) ?_
    (narrow x (EgressRun.Filter.octet f 0)) ?_
  · change (x.put 0 _)[7] + 0 = cfgPtr + 0
    simp [View.put,di]
  exact firstBranch (.fixed ip206538 rfl rfl rfl) (by decide +kernel) rfl rfl rfl (firstKeep x _) rfl

theorem nicFirst (read8 : ByteReads w) (ip : x.pc = 0x206574) (packet : Packet x.ram f)
    (lo : 54 ≤ f.size) (si : x.regs[6] = buf) (di : x.regs[7] = cfgPtr) :
    PacketRun w 3 x (Probe f 6 0x206581 x) := by
  refine read8 packet ip206574 (by decide) ip 6 (by omega) ?_ ?_
  · change x.regs[6] + 6 = buf + 6
    rw [si]
  apply StackOnly.RxRoute.HighCert.Checked.ofDirect
  refine compareAt (pc' := 0x20657b) (f := f) (i := 6) (.fixed ip206578 rfl rfl rfl) rfl rfl (by decide) ?_
    (narrow x (EgressRun.Filter.octet f 6)) ?_
  · change (x.put 0 _)[7] + 6 = cfgPtr + 6
    simp [View.put,di]
  exact firstBranch (.fixed ip20657b rfl rfl rfl) (by decide +kernel) rfl rfl rfl (firstKeep x _) rfl

theorem iteration (read8 : ByteReads w) (ip : x.pc = s.body) (ax : x.regs[0] = s.index n)
    (packet : Packet x.ram f) (lo : 54 ≤ f.size)
    (si : x.regs[6] = buf) (di : x.regs[7] = cfgPtr) (h : n < 5) :
    PacketRun w 5 x (Iteration s f n x) := by
  have fit := Nat.lt_trans (s.fit h) (show 12 < f.size by omega)
  have ea : x.ea (.sib 6 (some 0) 0 (.d8 s.disp)) 6 = buf + bump (s.offset n) := by
    change x.regs[6] + (x.regs[0] <<< (0 : Nat)) + s.disp.signExtend 64 = _
    rw [si,ax,s.address]
  cases s with
  | hop =>
    refine read8 packet ip206556 (by decide) ip _ fit ea ?_
    apply StackOnly.RxRoute.HighCert.Checked.ofDirect
    refine incIndex (s := .hop) (n := n) (pc' := 0x206560) (x := x) (b := EgressRun.Filter.octet f (Side.hop.offset n))
      (.fixed ip20655c rfl rfl rfl) rfl ax ?_
    refine indexedCompare (s := .hop) (n := n) (f := f) (pc' := 0x206565) (.fixed ip206560 rfl rfl rfl) rfl ax di h ?_
    exact fun _ => endTest (s := .hop) (n := n) (f := f) (.fixed ip206565 rfl rfl rfl) (.fixed ip206568 rfl rfl rfl) rfl (by decide +kernel) rfl (by decide)
  | nic =>
    refine read8 packet ip206596 (by decide) ip _ fit ea ?_
    apply StackOnly.RxRoute.HighCert.Checked.ofDirect
    refine incIndex (s := .nic) (n := n) (pc' := 0x2065a0) (x := x) (b := EgressRun.Filter.octet f (Side.nic.offset n))
      (.fixed ip20659c rfl rfl rfl) rfl ax ?_
    refine indexedCompare (s := .nic) (n := n) (f := f) (pc' := 0x2065a5) (.fixed ip2065a0 rfl rfl rfl) rfl ax di h ?_
    exact fun _ => endTest (s := .nic) (n := n) (f := f) (.fixed ip2065a5 rfl rfl rfl) (.fixed ip2065a8 rfl rfl rfl) rfl (by decide +kernel) rfl (by decide)

theorem loopStep (read8 : ByteReads w) (arg : Arguments f x) (ip : x.pc = s.head)
    (ax : x.regs[0] = s.index n) (lt : n < 5) :
    PacketRun w 7 x (Iteration s f n x) := by
  have check := loopGuard ip ax (Nat.le_of_lt lt)
  refine (StackOnly.RxRoute.HighCert.Checked.ofDirect check).bind (k := 5) ?_
  rintro y ⟨pc,regs,ram⟩
  rw [ite_eq_right (Nat.ne_of_lt lt)] at pc
  have move : Moved x s.body y := ⟨pc,by rw [regs]; exact .refl _ _,ram⟩
  have next := arg.after move
  refine (Mac.iteration read8 pc (by rw [regs]; exact ax) next.packet next.lo next.si next.di lt).weaken ?_
  intro z post
  have m := move.trans post.moved
  rw [ram] at m
  exact ⟨m,post.ax,post.cx⟩

theorem runTail (read8 : ByteReads w) (arg : Arguments f x) (ip : x.pc = s.head) (ax : x.regs[0] = s.index n)
    (count : n+k = 5) :
    PacketRun w (tailCost s x.ram f n k) x (Moved x (exitPc s (tailGood s x.ram f n k))) := by
  induction k generalizing n x with
  | zero =>
    have endN : n = 5 := by omega
    subst n
    apply StackOnly.RxRoute.HighCert.Checked.ofDirect
    refine (loopGuard ip ax (by decide)).weaken ?_
    rintro y ⟨pc,regs,ram⟩
    rw [ite_eq_left rfl] at pc
    exact ⟨pc,by rw [regs]; exact .refl _ _,ram⟩
  | succ k ih =>
    have lt : n < 5 := by omega
    rw [tailCost,tailGood]
    refine (Mac.loopStep read8 arg ip ax lt).bind ?_
    intro y it
    have move := it.moved
    by_cases eq : same x.ram f (s.offset n) = true
    · rw [ite_eq_left eq] at move
      rw [ite_eq_left eq,ite_eq_left eq]
      have path := ih (arg.after move) move.atPc it.ax (by omega)
      rw [move.ram] at path
      exact path.weaken fun _ => move.trans
    · rw [ite_eq_right eq] at move
      rw [ite_eq_right eq,ite_eq_right eq]
      exact StackOnly.RxRoute.HighCert.Checked.ofDirect ((mismatch move.atPc it.cx lt).weaken fun _ => move.trans)

theorem probe (read8 : ByteReads w) (arg : Arguments f x) (ip : x.pc = s.start) :
    PacketRun w 3 x (Probe f s.base s.init x) := by
  cases s
  · exact Mac.nextHopFirst read8 ip arg.packet arg.lo arg.si arg.di
  · exact Mac.nicFirst read8 ip arg.packet arg.lo arg.si arg.di

theorem runMac (read8 : ByteReads w) (arg : Arguments f x) (ip : x.pc = s.start) :
    PacketRun w (macCost s x.ram f) x (Moved x (exitPc s (macGood s x.ram f))) := by
  unfold macCost macGood
  refine (Mac.probe read8 arg ip).bind ?_
  intro y first
  have pc := first.pc
  by_cases eq : same x.ram f s.base = true
  · rw [ite_eq_left eq] at pc
    rw [ite_eq_left eq,ite_eq_left eq]
    have move : Moved x s.init y := ⟨pc,first.keep,first.ram⟩
    refine (StackOnly.RxRoute.HighCert.Checked.ofDirect (beginLoop pc)).bind ?_
    rintro z ⟨step,ax⟩
    have started := move.trans step
    have path := Mac.runTail (k := 5) read8 (arg.after started) started.atPc ax rfl
    rw [started.ram] at path
    exact path.weaken fun _ => started.trans
  · rw [ite_eq_right eq] at pc
    rw [ite_eq_right eq,ite_eq_right eq]
    exact .done ⟨pc,first.keep,first.ram⟩

theorem runAddresses (read8 : ByteReads w) (arg : Arguments f x) (ip : x.pc = 0x206533)
    (peer : AddressAt x.ram 0 cfg.nextHopMac) (nic : AddressAt x.ram 6 cfg.nicMac) :
    PacketRun w (addressCost x.ram f) x (Moved x (if addresses cfg f then 0x2065b7 else 0x2066e8)) := by
  have dest : macGood .hop x.ram f = macMatchesAt f 0 cfg.nextHopMac :=
    macGood_eq (s := .hop) peer f
  have src : macGood .nic x.ram f = macMatchesAt f 6 cfg.nicMac :=
    macGood_eq (s := .nic) nic f
  rw [addresses,← dest,← src,addressCost]
  refine (Mac.runMac read8 (s := .hop) arg ip).bind ?_
  intro y moved
  unfold exitPc at moved
  cases eq : macGood .hop x.ram f with
  | false =>
    simp only [eq,Bool.false_eq_true,ite_false,Bool.false_and] at moved ⊢
    exact .done moved
  | true =>
    simp only [eq,ite_true,Bool.true_and] at moved ⊢
    have path := Mac.runMac read8 (s := .nic) (arg.after moved) moved.atPc
    rw [moved.ram] at path
    exact path.weaken fun _ => moved.trans

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Mac
