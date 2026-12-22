import Kernel.Proofs.RoleLoaderPrepare
import Kernel.Proofs.ProcRecoveryValidateFinish

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RoleLoader
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Elf
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

abbrev Validated (w : InitialWorld) (r : Role) :=
  ProcRecovery.Validate.BootPost w r 0x123feb0 0x20160e 0x123ff68 0x123ff50

def CheckKeep := ProcRecovery.Validate.keep 0x123feb0 0x123ff50

def CallerBytes (i : Fin 16) (p : Addr) : Prop :=
  Window 0x123ff98 56 p ∨ Window ((proc i).toNat+728) 8 p

def ThroughArgs (i : Fin 16) (p : Addr) :=
  CallerBytes i p ∨ Common p ∨ Window 0x123ff50 20 p

structure LoadingElf (w : InitialWorld) (r : Role) (x u : View) : Prop where
  data : RoleData w (r.slot.val+1) u.ram
  entry : (memLoad u.ram 0x123ff50 64).toNat = elfEntry (r.bytes w)
  root : memLoad u.ram (proc r.slot + 728) 64 = c6iMetalLayout.slotPml4 r.slot
  ret : memLoad u.ram 0x123ff98 64 = 0x2081d4
  words : SpillWords x r.next u.ram
  ready : ∃ z, LoadReady w r z u

variable {w : InitialWorld} {r : Role} {x y z u : View} {i : Fin 16} {p : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem check_outside (h : p.toNat < 0x629580 ∨
    (0x629940 ≤ p.toNat ∧ p.toNat < 0x123fe48) ∨ 0x123ff64 ≤ p.toNat) :
    CheckKeep p := by
  unfold CheckKeep ProcRecovery.Validate.keep ProcRecovery.Validate.outside
    ProcRecovery.scratch Window
  simp only [BitVec.reduceToNat]
  omega

theorem after_validation (d : RoleData w (r.slot.val+1) y.ram)
    (ok : Validated w r y z) (pres : Present z.ram) :
    RoleData w (r.slot.val+1) z.ram := by
  refine d.frame (ok.frame.mono ?_) (d.rows.frame (ok.frame.mono ?_))
    (d.memory.frame (ok.frame.mono ?_)) pres
  · intro p hp; unfold Common Area at hp; exact check_outside (by omega)
  · intro p hp; have := Registry.loading_bounds hp; exact check_outside (by omega)
  · intro p hp; have := Registry.boot_bounds hp; exact check_outside (by omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem caller_validated (ok : Validated w r y z) : Frame (CallerBytes r.slot) y.ram z.ram := by
  refine ok.frame.mono ?_
  intro p hp
  have := proc_nat r.slot
  unfold CallerBytes Window at hp
  exact check_outside (by omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem through_bounds (hp : ThroughArgs i p) : ExecKeep p ∧ OutsideUnmap i 0x123fef0 p := by
  have := proc_nat i
  have := UserMap.count_nat i
  have := (SlotInit.bounds i 3 (by decide)).1
  unfold ThroughArgs CallerBytes Common Area Window at hp
  unfold ExecKeep ArgCopyKeep OutsideUnmap UserMap.leaves Window
  simp only [BitVec.reduceToNat]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem LoadReady.frame (h : LoadReady w r z u) : Frame (ThroughArgs r.slot) z.ram u.ram := by
  obtain ⟨_,entry,call⟩ := h.calls
  exact (entry.frame.mono fun _ hp => (through_bounds hp).1).trans
    (call.frame.mono fun _ hp => (through_bounds hp).2)

theorem loading_elf (c : Validating w r x y) (ok : Validated w r y z)
    (d : RoleData w (r.slot.val+1) z.ram) (h : LoadReady w r z u) :
    LoadingElf w r x u := by
  have f := (caller_validated ok).trans (h.frame.mono fun _ => Or.inl)
  have t := d.frame (h.frame.mono fun _ hp => .inr (.inl hp)) h.loading h.memory h.caller.present
  refine ⟨t,?_,(f.load ?_).trans c.root,(f.load ?_).trans c.ret,c.words.frame (f.mono ?_),⟨z,h⟩⟩
  · have words : Frame (Window 0x123ff50 20) z.ram u.ram :=
      h.frame.mono fun _ hp => .inr (.inr hp)
    rw [words.load (a := 0x123ff50) (n := 64) (by simp [Inside,Window]; intros; omega)]
    exact ok.entry
  · have := proc_nat r.slot
    have pos : (proc r.slot + 728).toNat = (proc r.slot).toNat + 728 := addr_sum _ 728 (by omega)
    exact ⟨by omega,by omega,fun p lo hi => .inr ⟨by omega,by omega⟩⟩
  · simp [Inside,CallerBytes,Window]; intros; omega
  · intro p hp; left; unfold Window at hp ⊢; omega

def validateLoadCost (w : InitialWorld) (r : Role) :=
  ProcRecovery.Validate.cost (r.bytes w) + (argCost r + 131112)

end Kernel.Proofs.Direct.RoleLoader
