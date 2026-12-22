import Kernel.Proofs.PrepRamUserInstrWrites
import Kernel.Proofs.UserAccessChain

namespace Kernel.Proofs.Direct.UserInstr.Strings
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000
set_option pp.maxSteps 450

variable {i : Fin 16} {s : BusCpu} {a : Int} {n : Nat} {c : Instruction_Context}

theorem Iteration.congr {act act' : Walk.Action Unit}
    (run : ∀ z, Prefix.Variant i s z → act.run z = act'.run z)
    (h : Iteration i s act') : Iteration i s act := by
  obtain ⟨r,d,ok,post⟩ := h
  exact ⟨r,d,ok,fun z v => (run z v).trans (post z v)⟩

def afterSource (d : Change) : Change := {d with events := d.events ++ ["load"]}

theorem source_apply (d : Change) (z : BusCpu) :
    d.apply (dataAccess z "load") = (afterSource d).apply z := by
  unfold Change.apply afterSource
  simp only [List.map_append,List.append_assoc]
  rfl

theorem fault_sound {e : UserAccess.Fault} (s : BusCpu) (err : DataFault e) (i : Fin 16) :
    Sound i s (.error e) (record (afterFetches s 1) [] []) := by
  refine ⟨?_,.refl _,fun _ hx => (List.not_mem_nil hx).elim⟩
  rintro _ he
  cases he
  exact err

def loadTail (a : Int) (n : Nat) (v : BitVec n) : Walk.Action Unit := do
  Write_RAX (size := n) v
  let k ← Std.Integer.Positive_Divide n 8
  directed k (addSI a)

def loaded (s : BusCpu) (a : Int) (v : BitVec n) : BusCpu :=
  stepSI ((Operand.reg 0 : Operand n).write s v) a (delta s.RFLAGS n)

theorem loadTail_run (s : BusCpu) (ha : AddressSize a) (w : Size n) (v : BitVec n) :
    (loadTail a n v).run s = (.ok (),loaded s a v) := by
  unfold loadTail
  rw [specM_bind_run _ _ (writeRAX_run_of_nat s n w v)]
  refine (specM_bind_run _ _ (divide n _)).trans ?_
  rw [directed_run _ n]
  exact addSI_run _ ha _

variable [inst : Bindings]

theorem Iteration.load {seg : Segment} {off addr : Addr}
    (h : UserState.Hardware inst i s) (holes : Holes s.external.ram)
    (backed : UserRun.SlotBacked s.external.ram i) (hs : SegmentOK seg off addr)
    (w : Size n) (k : BitVec n → Walk.Action Unit)
    (cont : ∀ v, Iteration i (dataAccess s "load") (k v)) :
    Iteration i s (Logical_Mem_Read seg off n .Memory_Read .Normal_Alignment false >>= k) := by
  rcases UserAccess.read h holes backed hs w.width .Normal_Alignment .Memory_Read (.inl rfl)
    false (by simp) (by simp) with ⟨e,err,bad⟩ | ⟨v,good⟩
  · refine ⟨_,_,fault_sound s err i,?_⟩
    intro z vz
    have run := bad z vz
    obtain ⟨_,_,_,_,rfl⟩ := vz
    exact specM_bind_run_error _ _ run
  · obtain ⟨r,d,ok,post⟩ := cont v
    refine ⟨r,afterSource d,⟨ok.allowed,ok.flags,ok.stores⟩,?_⟩
    intro z vz
    refine (specM_bind_run _ _ (good z vz)).trans ?_
    rw [post _ (variantLoad vz),source_apply]

theorem loadHead (s : BusCpu) (mode : c.is_mode64 = true) (ha : AddressSize a) (w : Size n) :
    (Instructions.Operations.LOAD_STRING a n c).run s =
      (Logical_Mem_Read (effSegment c s.DS) (offset a (rsi.read s)) n .Memory_Read
        .Normal_Alignment false >>= loadTail a n).run s := by
  unfold Instructions.Operations.LOAD_STRING
  simp only [assert_of_true ha.valid,assert_of_true w.valid,pure_bind]
  rw [specM_bind_run _ _ (get_run s),getEffectiveSegment_run_eff c s.DS mode]
  refine (specM_bind_run _ _ rfl).trans ?_
  refine (specM_bind_run _ _ (rsi_run s)).trans ?_
  refine (specM_bind_run _ _ (extend_run s ha _)).trans ?_
  rfl

theorem lods {addr : Addr} (h : UserState.Hardware inst i s) (holes : Holes s.external.ram)
    (backed : UserRun.SlotBacked s.external.ram i) (mode : c.is_mode64 = true)
    (hs : SegmentOK (effSegment c s.DS) (offset a (rsi.read s)) addr)
    (ha : AddressSize a) (w : Size n) :
    Iteration i s (Instructions.Operations.LOAD_STRING a n c) := by
  refine Iteration.congr ?_ (Iteration.load h holes backed hs w (loadTail a n) ?_)
  · intro z vz
    obtain ⟨_,_,_,_,rfl⟩ := vz
    exact loadHead _ mode ha w
  intro v
  let d := initial (dataAccess s "load")
  refine ⟨.ok (), (d.acc v).index 6 a (delta d.flags n),
    ⟨(fun _ he => nomatch he),.refl _,fun _ hx => (List.not_mem_nil hx).elim⟩,?_⟩
  intro z vz
  rw [loadTail_run _ ha w v]
  conv => lhs; rw [← initial_apply vz,loaded,flags_apply,acc_apply,si_apply]

end Kernel.Proofs.Direct.UserInstr.Strings
