import Kernel.Proofs.FamilyWait4SlotWhole

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open FamilyWait4 (Stack pushRam firstZombie anySelected Selected anyPid slot stateAt
  parentAt pidAt callerPid)
open SlotModel.SysTransition (slot_field slot_parent' proc_pid entryLoad codeNoneS TrapCodeX WaitKcS)
open SlotModel.Kill (stateWord pidWord parentWord)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {x : View} {S : Addr} {i v : Fin 16} {m : Ram} {p si : Addr}

private theorem selectedSome {a : Nat} (sel : Selected m p si a) :
    ∀ left k, k ≤ a → a < k + left → anySelected m p si left k = true
  | 0, _, _, hi => by omega
  | left+1, k, lo, hi => by
    unfold anySelected
    rcases Nat.eq_or_lt_of_le lo with rfl | lt
    · simp [sel]
    rw [selectedSome sel left (k+1) lt (by omega)]
    simp

private theorem slotPid {k : Nat} (hk : k < 16) :
    slot k + (4 : Addr) = ProcessRun.fieldAddr ⟨k,hk⟩ 692 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,FamilyWait4.slot_toNat hk,ProcessRun.field_nat _ (by decide)]
  simp
  omega

structure LiveTarget (m : Ram) (i v : Fin 16) (si : Addr) : Prop where
  specific : anyPid si = false
  live : stateWord m v = 1 ∨ stateWord m v = 2
  parent : parentWord m v = pidWord m i
  target : pidWord m v = si.setWidth 32
  unique : ∀ u, stateWord m u = 3 → parentWord m u = pidWord m i →
    pidWord m u = pidWord m v → u = v

theorem LiveTarget.scan (h : LiveTarget x.ram i v x.regs[6]) (hw : valid w)
    (stack : Stack S) (proc : x.regs[7] = Transport.proc KernelLinkMap.pinned i) :
    firstZombie (pushRam S (HighCert.mask w x)) x.regs[7] x.regs[6] 16 0 = none ∧
    anySelected (pushRam S (HighCert.mask w x)) x.regs[7] x.regs[6] 16 0 = true := by
  let a := pushRam S (HighCert.mask w x)
  have fl (u : Fin 16) (off : Nat) (ho : off + 4 ≤ 912) :
      memLoad a (ProcessRun.fieldAddr u off) 32 =
        memLoad x.ram (ProcessRun.fieldAddr u off) 32 := by
    have fn := ProcessRun.field_nat u (off := off) (by omega)
    have := u.isLt
    exact entryLoad hw stack (by rw [fn]; omega) (by rw [fn]; omega)
  have st (u : Fin 16) : FamilyWait4.stateAt a u.val = stateWord x.ram u := by
    unfold FamilyWait4.stateAt
    rw [slot_field u.isLt]
    exact fl u 688 (by decide)
  have par (u : Fin 16) : parentAt a u.val = parentWord x.ram u := by
    unfold parentAt
    rw [slot_parent' u.isLt]
    exact fl u 696 (by decide)
  have pid (u : Fin 16) : pidAt a u.val = pidWord x.ram u := by
    unfold pidAt
    rw [slotPid u.isLt]
    exact fl u 692 (by decide)
  have caller : callerPid a x.regs[7] = pidWord x.ram i := by
    unfold callerPid
    rw [proc,proc_pid]
    exact fl i 692 (by decide)
  change firstZombie a x.regs[7] x.regs[6] 16 0 = none ∧ anySelected a x.regs[7] x.regs[6] 16 0 = true
  constructor
  · cases hz : firstZombie a x.regs[7] x.regs[6] 16 0 with
    | none => rfl
    | some u =>
      obtain ⟨_,lt,⟨_,pp,choose⟩,dead⟩ := FamilyWait4.firstZombie_spec 16 0 u hz
      let r : Fin 16 := ⟨u,lt⟩
      have killed := (st r).symm.trans dead
      have which : pidAt a r.val = x.regs[6].setWidth 32 :=
        choose.resolve_left fun eq => by rw [h.specific] at eq; contradiction
      have eq := h.unique r killed ((par r).symm.trans (pp.trans caller))
        ((pid r).symm.trans (which.trans h.target.symm))
      rw [eq] at killed
      rcases h.live with one | two
      · exact absurd (one.symm.trans killed) (by decide)
      exact absurd (two.symm.trans killed) (by decide)
  apply selectedSome (a := v.val) _ 16 0 (Nat.zero_le _) v.isLt
  refine ⟨?_,(par v).trans (h.parent.trans caller.symm),.inr ((pid v).trans h.target)⟩
  rw [st v]
  rcases h.live with one | two
  · rw [one]; decide
  rw [two]; decide

variable [Kernel.Proofs.NetworkConfig]

theorem LiveTarget.code {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
    (h : LiveTarget x.ram i v x.regs[6]) (hw : valid w) (safe : HighCert.Protects w J)
    (stack : Stack S) (ip : x.pc = 0x201c50) (sp : x.regs[4] = S)
    (caller : Inside Inputs (x.regs[7] + 0x2b4) 4)
    (low : (memLoad (HighCert.mask w x).ram S 64).toNat < 2^30)
    (proc : x.regs[7] = Transport.proc KernelLinkMap.pinned i)
    (options : x.regs[1] = 0) :
    ∃ n, TrapCodeX D J w e sig (WaitKcS C D J w e sig) n x (fun y => ∃ z : View,
      FamilyWait4.Returned S (HighCert.mask w x) kBlock (pushRam S (HighCert.mask w x)) z ∧
        HighCert.Shadow w z y) := by
  obtain ⟨none,sel⟩ := h.scan hw stack proc
  obtain ⟨n,code⟩ := codeNoneS (C := C) (D := D) (J := J) (e := e) (sig := sig)
    hw safe stack ip sp caller low none
  refine ⟨n,code.weaken fun y ⟨z,r,sh⟩ => ⟨z,?_,sh⟩⟩
  rw [sel,options] at r
  exact r

end Kernel.Proofs.Direct.ProcessSwitch
