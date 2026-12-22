import Kernel.Proofs.FxStateStores
import Kernel.Proofs.FxStateSavePlan

namespace Kernel.Proofs.Direct.FxState.Save
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware Schedule.SlotMem X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 270000
set_option exponentiation.threshold 392
set_option backward.isDefEq.lazyWhnfCore false

abbrev Action := Runtime.SpecM X86.Exception BusCpu

variable [inst : Bindings] {s : BusCpu} {seg : Segment} {i : Fin 16}

noncomputable def commitField (seg : Segment) : Write → Action Unit
  | .none => pure ()
  | .store (n := n) a v => Logical_Mem_Write (size := n) seg a v

theorem commit_run (h : Ready s seg) {d : Write} (hp : permitted i d) :
    (commitField seg d).run s = (.ok (),issue s d) := by
  cases d with
  | none => rfl
  | store a v => exact h.store hp

noncomputable def putSt (seg : Segment) (a : Addr) (j : Int) : Action Unit := do
  let physical : Int := Runtime.Unsigned (← X86.Helpers.Std.Bits.Add_int
    (n := 3) (← FP87_Status.TOP) j)
  let extra : BitVec 49 ← Runtime.requireSliceLow (0 : BitVec 392) (j * 49) 49
  let payload : F80_Type ← do
    Runtime.assert (physical < 8)
    Runtime.assert (0 ≤ physical)
    pure (← FP87.get physical)
  if (extra[48 +: 1] == 0b1) then
    Logical_Mem_Write (size := 128) seg a
      (Runtime.concatBits (leftSize := 48) (rightSize := 80) extra[47:0] payload)
  else
    Logical_Mem_Write (size := 80) seg a payload

noncomputable def putXmm (seg : Segment) (a : Addr) (j : Int) : Action Unit := do
  Logical_Mem_Write (size := 128) seg a (Runtime.sliceInclusive
    (← (do Runtime.assert (j < 32); Runtime.assert (0 ≤ j); pure (← ZMM.get j))) 127 0)

omit inst in
private theorem padding (s : BusCpu) (j : Int) (hj : 0 ≤ j ∧ j < 8) :
    (Runtime.requireSliceLow (0 : BitVec 392) (j*49) 49 : Action _).run s = (.ok 0#49,s) := by
  let r : Fin 8 := ⟨j.toNat,by omega⟩
  have e : j = (r.val : Int) := by dsimp [r]; omega
  rw [e]
  have all (x : Fin 8) : (Runtime.requireSliceLow (0 : BitVec 392)
      ((x.val : Int)*49) 49 : Action _).run s = (.ok 0#49,s) := by
    finite_cases x <;> rfl
  exact all r

theorem putSt_run (s : BusCpu) (seg : Segment) (a : Addr) (j : Int) (hj : 0 ≤ j ∧ j < 8) :
    (putSt seg a j).run s = (commitField seg (.store a (stValue s j))).run s := by
  unfold putSt
  refine (specM_bind_run _ _ (fp87StatusTOP_run s)).trans ?_
  refine (specM_bind_run _ _ (liftM_run_of_ok
    (stdAddInt_eq_ok (n := 3) (fswTop s.FP87_Status) j (by decide)) s)).trans ?_
  refine (specM_bind_run _ _ (padding s j hj)).trans ?_
  let r := fswTop s.FP87_Status + BitVec.ofInt 3 j
  have pos : decide (0 ≤ Runtime.Unsigned r) = true := by simp [unsigned_eq]
  have lt : decide (Runtime.Unsigned r < 8) = true := by simp [unsigned_eq,toNat3_lt]
  refine (specM_bind_run _ _ (show (Runtime.assert (Runtime.Unsigned r < 8) : Action Unit).run s =
    (.ok (),s) by rw [assert_of_true lt]; rfl)).trans ?_
  refine (specM_bind_run _ _ (show (Runtime.assert (0 ≤ Runtime.Unsigned r) : Action Unit).run s =
    (.ok (),s) by rw [assert_of_true pos]; rfl)).trans ?_
  refine (specM_bind_run _ _ (fp87Get_run s _ r rfl)).trans ?_
  rfl

omit inst in
private theorem getXmm (s : BusCpu) (j : Int) (hj : 0 ≤ j ∧ j < 16) :
    (do Runtime.assert (j < 32); Runtime.assert (0 ≤ j); pure (← ZMM.get j) : Action _).run s =
      (.ok s.ZMM[xmReg j],s) := by
  have lt : j < 32 := by omega
  have hh : j.toNat < 32 := by omega
  simp [ZMM.get,x86_runtime,hj.1,lt,xmReg,Nat.mod_eq_of_lt hh]
  rfl

theorem putXmm_run (s : BusCpu) (seg : Segment) (a : Addr) (j : Int) (hj : 0 ≤ j ∧ j < 16) :
    (putXmm seg a j).run s = (commitField seg (.store a (xmmValue s j))).run s := by
  unfold putXmm
  refine (specM_bind_run _ _ (getXmm s j hj)).trans ?_
  rfl

theorem probe_first (h : Ready s seg) (u : BusCpu) (priv : u.CPL = 0) (i : Fin 16) :
    (do let _ ← Translate_Linear_To_Physical.interpreted
          (probeFirst u seg (slot i)) .Memory_Write
        pure () : Action Unit).run s = (.ok (),s) := by
  have b := slot_bounds i
  obtain ⟨_,tr,_⟩ := h.core.low_access (probeFirst u seg (slot i)) .Memory_Write 16 rfl
    (by decide) rfl (priv.trans h.core.priv.symm) (by change 0x100000 ≤ (slot i).toNat; omega)
    (by change (slot i).toNat + 16 ≤ 2^30; omega)
  refine (specM_bind_run _ _ tr).trans ?_
  rfl

theorem probe_last (h : Ready s seg) (u : BusCpu) (priv : u.CPL = 0) (i : Fin 16) :
    (do let _ ← Translate_Linear_To_Physical.interpreted
          (probeLast u seg (slot i)) .Memory_Write
        pure () : Action Unit).run s = (.ok (),s) := by
  have part := slot_part i 415 1 (by decide)
  obtain ⟨_,tr,_⟩ := h.core.low_access (probeLast u seg (slot i)) .Memory_Write 1 rfl
    (by decide) rfl (priv.trans h.core.priv.symm) part.2.1 part.1
  refine (specM_bind_run _ _ tr).trans ?_
  rfl

end Kernel.Proofs.Direct.FxState.Save
