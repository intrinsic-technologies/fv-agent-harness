import Kernel.Proofs.UserAccessEnterEffects

namespace Kernel.Proofs.Direct.UserAccess.Enter
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open UserInstr.Prefix (SM Variant)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false
set_option pp.maxSteps 350

variable {s : BusCpu} {i : Fin 16} {n : Nat} {α β : Type} {a : SM α}

theorem Pass.step {k : α → SM β} (x : α)
    (run : ∀ z, Variant i s z → a.run z = (.ok x,z)) (rest : Pass i s (k x)) :
    Pass i s (a >>= k) := rest.lift fun z hz => specM_bind_run _ _ (run z hz)

theorem Pass.get {k : BusCpu → SM β} (rest : Pass i s (k s))
    (eq : ∀ z, Variant i s z → k z = k s) : Pass i s (get >>= k) :=
  rest.lift fun z hz => (specM_bind_run _ _ (get_run z)).trans (by rw [eq z hz])

theorem stackStep {k : α → SM Unit} (x : α)
    (run : ∀ z, Variant i s z → a.run z = (.ok x,z)) (rest : StackRun i s (k x)) :
    StackRun i s (a >>= k) := liftStack rest fun z hz => specM_bind_run _ _ (run z hz)

theorem stackGet {k : BusCpu → SM Unit} (rest : StackRun i s (k s))
    (eq : ∀ z, Variant i s z → k z = k s) : StackRun i s (get >>= k) :=
  liftStack rest fun z hz => (specM_bind_run _ _ (get_run z)).trans (by rw [eq z hz])

variable [inst : Bindings]

theorem Ready.push (h : Ready inst i s) (size : StackSize n) (old : Addr) (v : BitVec n) :
    Pass i s (Push_Stack s.SS old s.CS n n v false) := by
  rcases UserAccess.push h.hardware h.holes h.backed h.stack h.cs old v size size false with
      ⟨e,bits,err,fail⟩ | ⟨ops,hc,run⟩
  · refine ⟨.error e,⟨oracleSkip s.oracle bits,[],[]⟩,by simp [Confined],
      fun _ eq => by cases eq; exact err,?_⟩
    intro z hz
    rw [fail z hz]
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  · refine ⟨.ok (old - BitVec.ofNat 64 (n/8)),⟨oracleSkip s.oracle 336,["store"],ops⟩,hc,
      fun _ eq => by contradiction,?_⟩
    intro z hz
    rw [run z hz]
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl

theorem Ready.read (h : Ready inst i s) (size : StackSize n) (off : Addr) :
    Pass i s (Logical_Mem_Read s.SS off n .Memory_Read .Normal_Alignment false) := by
  rcases UserAccess.read h.hardware h.holes h.backed (h.raw off) size.width .Normal_Alignment
      .Memory_Read (.inl rfl) false (by simp) (by simp) with ⟨e,err,fail⟩ | ⟨v,run⟩
  · refine ⟨.error e,⟨(afterFetches s 1).oracle,[],[]⟩,by simp [Confined],
      fun _ eq => by cases eq; exact err,?_⟩
    intro z hz
    rw [fail z hz]
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  · refine ⟨.ok v,⟨(dataAccess s "load").oracle,["load"],[]⟩,by simp [Confined],
      fun _ eq => by contradiction,?_⟩
    intro z hz
    rw [run z hz]
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl

theorem Ready.probe (h : Ready inst i s) (size : StackSize n) (off : Addr) :
    Pass i s (Check_Logical_Address_Is_Writable s.SS off n .Normal_Alignment) := by
  obtain ⟨r,err,run⟩ := writable h.hardware h.holes h.backed (h.raw off) size.width .Normal_Alignment
  refine ⟨r,⟨(afterFetches s 1).oracle,[],[]⟩,by simp [Confined],err,?_⟩
  intro z hz
  rw [run z hz]
  obtain ⟨_,_,_,_,rfl⟩ := hz
  rfl

end Kernel.Proofs.Direct.UserAccess.Enter
