import Kernel.Proofs.ProcessRunFrame

namespace Kernel.Proofs.Direct.ProcessRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {b c : PlatformState} {i j : Fin 16} {a t n : Nat} {v : BitVec n}

def ProcStore (b c : PlatformState) (i : Fin 16) (a : Nat) {n : Nat} (v : BitVec n) :=
  Frame RoleBytes (memStore b.cpu.external (fieldAddr i a) v) c.cpu.external

theorem ProcStore.apart (w : ProcStore b c i a v) (bound : a + n/8 ≤ 912)
    (lo : 688 ≤ t) (hi : t ≤ 712) (apart : i ≠ j ∨ a + n/8 ≤ t ∨ t + 4 ≤ a) :
    FieldEq b c j t := by
  have sep : Separate (fieldAddr i a) (n/8) (fieldAddr j t) (32/8) := by
    unfold Separate
    rw [field_nat i (by omega),field_nat j (by omega)]
    omega
  apply UInt32.toBitVec_inj.mp
  exact (role_read w j lo hi).trans ((read_past _ _ _ _ _ sep).trans (field_load b j (by omega)))

theorem ProcStore.other (w : ProcStore b c i a v) (bound : a + n/8 ≤ 912)
    (neq : i ≠ j) (now : live lm c j) : live lm b j ∧ SameIdentity b c j :=
  ⟨live_before (w.apart bound (by decide) (by decide) (.inl neq)) now,
    same_fields fun _ lo hi => w.apart bound (by omega) hi (.inl neq)⟩

theorem ProcStore.dword {d : UInt32} (w : ProcStore b c i a d.toBitVec)
    (lo : 688 ≤ a) (hi : a ≤ 712) : field c i a = d :=
  UInt32.toBitVec_inj.mp ((role_read w i lo hi).trans (read_back _ _ _ rfl (by decide)))

theorem ProcStore.state {d : BitVec 32} (w : ProcStore b c i 688 d) :
    SameIdentity b c i :=
  same_fields fun _ lo hi => w.apart (by decide) (by omega) hi (.inr (.inl (by omega)))

theorem RoleStep.reschedule {d : BitVec 32} (w : ProcStore b c i 688 d)
    (prev : live lm b i) : RoleStep b c := by
  intro slot now
  by_cases eq : i = slot
  · subst slot
    exact .inl ⟨prev,w.state⟩
  · exact .inl (w.other (by decide) eq now)

theorem RoleStep.prepare (w : ProcStore b c i a v) (lo : 692 ≤ a)
    (bound : a + n/8 ≤ 912) (free : field b i lm.procStateOff = 0) :
    RoleStep b c := by
  intro slot now
  by_cases eq : i = slot
  · subst slot
    have state : FieldEq b c i 688 :=
      w.apart bound (by decide) (by decide) (.inr (.inr lo))
    exact (free_not_live free (live_before state now)).elim
  · exact .inl (w.other bound eq now)

theorem RoleStep.publish (w : ProcStore b c i 688 1#32) (big : 3 ≤ i.val)
    (free : field b i lm.procStateOff = 0) (init : Child b i) :
    RoleStep b c ∧ field c i lm.procStateOff = 1 := by
  refine ⟨?_,ProcStore.dword (d := 1) w (by decide) (by decide)⟩
  intro slot now
  by_cases eq : i = slot
  · subst slot
    have f := w.state
    exact .inr ⟨big,free,fun h => init.pid (f.pid.symm.trans h),f.uid.trans init.uid,
      f.net.trans init.net,f.fs.trans init.fs,f.fork.trans init.fork⟩
  · exact .inl (w.other (by decide) eq now)

theorem RoleStep.zombie (w : ProcStore b c i 688 3#32) : RoleStep b c ∧ ¬ live lm c i := by
  have state : field c i lm.procStateOff = 3 :=
    ProcStore.dword (d := 3) w (by decide) (by decide)
  have dead : ¬ live lm c i := by
    unfold live
    unfold field at state
    rw [state]
    decide
  refine ⟨?_,dead⟩
  intro slot now
  by_cases eq : i = slot
  · subst slot
    exact (dead now).elim
  · exact .inl (w.other (by decide) eq now)

theorem RoleStep.release (w : ProcStore b c i 688 0#64) :
    RoleStep b c ∧ field c i lm.procStateOff = 0 := by
  have bytes : BusMemory.ValueAt (memStore b.cpu.external (fieldAddr i 688) 0#64)
      (fieldAddr i 688) 0#32 := by
    intro k hk
    rw [show peek _ _ = some (storedByte 0#64 k) from
      memStore_getElem?_self_of_le b.cpu.external (fieldAddr i 688) 0#64 (by decide) k (by omega)]
    simp [storedByte]
  have state : field c i lm.procStateOff = 0 :=
    UInt32.toBitVec_inj.mp ((role_read w i (by decide) (by decide)).trans (bytes.ram rfl))
  refine ⟨?_,state⟩
  intro slot now
  by_cases eq : i = slot
  · subst slot
    exact (free_not_live state now).elim
  · exact .inl (w.other (by decide) eq now)

theorem RoleStep.orphan {s : TraceStates} {k : Nat} (r : Roles s k)
    (w : ProcStore (s k) c i 696 0#32) : RoleStep (s k) c := by
  intro slot now
  by_cases eq : i = slot
  · subst slot
    have prev := live_before (w.apart (j := i) (t := 688) (by decide)
      (by decide) (by decide) (.inr (.inr (by decide)))) now
    refine .inl ⟨prev,?_,?_,?_,?_,?_,?_⟩
    · exact w.apart (by decide) (by decide) (by decide) (.inr (.inr (by decide)))
    · intro small
      exact (ProcStore.dword (d := 0) w (by decide) (by decide)).trans (r.boot i prev small).2.symm
    all_goals exact w.apart (by decide) (by decide) (by decide) (.inr (.inl (by decide)))
  · exact .inl (w.other (by decide) eq now)

end Kernel.Proofs.Direct.ProcessRun
