import Kernel.Proofs.FxStateRestore
import Kernel.Proofs.PrepRam

namespace Kernel.Proofs.Direct.FxState
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Statement
open scoped X86.Machine.Hardware PrepRam
set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore false

def clearFP (s : RamState) : RamState :=
  {s with
    MXCSR := 0x1f80, FP87_Control := 0x37f, FP87_Status := 0, FP87_Tag_Word := 0xffff,
    FP87_FOP := 0, FP87_FIP := 0, FP87_FDP := 0, FP87_FCS := 0, FP87_FDS := 0,
    FP87 := default, ZMM := bootZmm s.ZMM}

def initResult (s : RamState) : RamState :=
  finishStep (finishDecoded false (clearFP (afterLoads (probe (transferInput s 4)) 29)))

private def clearStack (fp : Runtime.Array 8 F80_Type) : Runtime.Array 8 F80_Type :=
  (Runtime.intRange 0 7).foldl (fun r i => fprSet r (BitVec.ofInt 3 i) 0) fp

private theorem clearStack_eq (fp : Runtime.Array 8 F80_Type) : clearStack fp = default := by
  have r : Runtime.intRange 0 7 = [0,1,2,3,4,5,6,7] := by decide
  change clearStack fp = Vector.replicate 8 0#80
  simp only [clearStack,r,List.foldl_cons,List.foldl_nil,fprSet]
  apply Vector.ext
  intro i hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp (config := {decide := true}) [Vector.getElem_set, fprIndex]

private theorem more_loads (s : RamState) (n : Nat) :
    afterLoads (dataAccess s "load") n = afterLoads s (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun t => dataAccess t "load") ih

private def emptyTags (s : RamState) : RamState := {s with FP87_Tag_Word := 0xffff}

private theorem stack_loop (xs : List Int) (s : RamState) (h : s.FP87_Status = 0) :
    emptyTags (xs.foldl (fun t i => stStep initial i t) s) =
      {emptyTags (afterLoads s xs.length) with
        FP87 := xs.foldl (fun r i => fprSet r (BitVec.ofInt 3 i) 0) s.FP87} := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    have fp : (stStep initial i s).FP87 = fprSet s.FP87 (BitVec.ofInt 3 i) 0 := by
      change fprSet s.FP87 (fswTop s.FP87_Status + BitVec.ofInt 3 i) 0 = _
      rw [h,show fswTop 0 = 0#3 by rfl, BitVec.zero_add]
    simp only [List.foldl_cons, List.length_cons, ih (stStep initial i s) h, fp]
    rw [← more_loads]
    generalize xs.length = n
    induction n with
    | zero => rfl
    | succ n hn => exact congrArg (fun t => dataAccess t "load") hn

private def emptyStack (s : RamState) : RamState := {emptyTags s with FP87 := default}

private theorem emptyStack_after (s : RamState) (n : Nat) :
    emptyStack (afterLoads s n) = afterLoads (emptyStack s) n := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg (fun t => dataAccess t "load") ih

private theorem processed_init (s : RamState) :
    processed (scalar initial s) = scalar initial s := by
  have h : process 0 0x37f 0 = 0 := by decide +kernel
  exact congrArg (fun v => {scalar initial s with FP87_Status := v}) h

private theorem tagged_init (s : RamState) :
    tagged initial (scalar initial s) = afterLoads (emptyStack (scalar initial s)) 8 := by
  unfold tagged
  rw [processed_init, ← emptyStack_after]
  change {stResult initial (scalar initial s) with
    FP87_Tag_Word := expand (stResult initial (scalar initial s)).FP87 0} = _
  rw [expand_empty]
  have loop := stack_loop (Runtime.intRange 0 7) (scalar initial s) rfl
  change emptyTags (stResult initial (scalar initial s)) =
    {emptyTags (afterLoads (scalar initial s) 8) with FP87 := clearStack s.FP87} at loop
  rw [clearStack_eq] at loop
  exact loop

private abbrev Bank := Runtime.Array 32 (BitVec 512)

private def clearLane (z : Bank) (i : Fin 32) : Bank :=
  Vector.set z i (clearXmm z[i])

private theorem lane_value (xs : List (Fin 32)) (z : Bank) (j : Fin 32) :
    (xs.foldl clearLane z)[j] = if j ∈ xs then clearXmm z[j] else z[j] := by
  induction xs generalizing z with
  | nil => simp
  | cons i xs ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases h : j = i
    · subst i
      have twice (x : BitVec 512) : clearXmm (clearXmm x) = clearXmm x :=
        xmmMerge_xmmMerge 0 0 x
      simp only [clearLane, Fin.getElem_fin, Vector.getElem_set_self, twice, ite_self,
        true_or, ↓reduceIte]
    · have ne : i.val ≠ j.val := fun eq => h (Fin.ext eq.symm)
      simp only [h, false_or, clearLane, Fin.getElem_fin, Vector.getElem_set_ne _ _ ne]

private theorem clear_lanes (z : Bank) :
    ((Runtime.intRange 0 15).map xmReg).foldl clearLane z = bootZmm z := by
  have hit : ∀ j : Fin 32, j ∈ (Runtime.intRange 0 15).map xmReg ↔ j.val < 16 := by decide
  apply Vector.ext
  intro i hi
  rw [bootZmm, Vector.getElem_ofFn]
  exact (lane_value _ z ⟨i,hi⟩).trans (by simp only [hit])

private theorem loads_set (s : RamState) (z : Bank) (n : Nat) :
    afterLoads {s with ZMM := z} n = {afterLoads s n with ZMM := z} := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg (fun t => dataAccess t "load") ih

private theorem xmm_loop (xs : List Int) (s : RamState) :
    xs.foldl (fun t i => xmmStep initial i t) s =
      {afterLoads s xs.length with ZMM := (xs.map xmReg).foldl clearLane s.ZMM} := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    rw [List.foldl_cons, ih, List.length_cons, ← more_loads]
    rw [xmmStep, loads_set]
    rfl

private theorem xmm_init (s : RamState) :
    xmmResult initial s = {afterLoads s 16 with ZMM := bootZmm s.ZMM} := by
  unfold xmmResult
  rw [xmm_loop, clear_lanes]
  rfl

private theorem clear_init (s : RamState) :
    emptyStack (scalar initial s) = {clearFP s with ZMM := s.ZMM} := rfl

private theorem clear_after (s : RamState) (n : Nat) :
    afterLoads (clearFP s) n = clearFP (afterLoads s n) := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg (fun t => dataAccess t "load") ih

private theorem loads_add (s : RamState) (m n : Nat) :
    afterLoads (afterLoads s m) n = afterLoads s (m+n) := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg (fun t => dataAccess t "load") ih

private theorem zmm_after (s : RamState) (n : Nat) : (afterLoads s n).ZMM = s.ZMM := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

private theorem transfer_init (s : RamState) :
    transferResult initial s = clearFP (afterLoads (probe s) 29) := by
  unfold transferResult
  rw [tagged_init, xmm_init, loads_add, zmm_after, clear_init, loads_set, clear_after,
    loads_add]
  rfl

private theorem init_eq (s : RamState) : restoreResult initial s = initResult s :=
  congrArg (fun t => finishStep (finishDecoded false t)) (transfer_init (transferInput s 4))

theorem init_noPort (s : RamState) : NoPort s.traceEventsRev (initResult s).traceEventsRev :=
  ⟨List.replicate 29 "load",rfl⟩

theorem initial_mapping [Kernel.Proofs.NetworkConfig] [inst : Bindings] (s : RamState) (core : PrepRam.Core inst s)
    (im : Immutable s.external) : Mapping s (nullDataSegment s.DS) 0x20c040 := by
  refine ⟨core, SegAccess.nullData _ (core.seg false).1 (core.seg false).2, ?_⟩
  intro d n fits
  have val : (0x20c040#64 + BitVec.ofNat 64 d).toNat = 0x20c040 + d := by
    apply addr_sum
    simp only [BitVec.reduceToNat]; omega
  change DataReadable s (0x20c040#64 + BitVec.ofNat 64 d) n
  refine ⟨?_,⟨?_,.inr ?_⟩,?_⟩
  · change (0x20c040#64 + BitVec.ofNat 64 d).toNat + n ≤ 2^30
    omega
  · omega
  · omega
  · intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    change (peek s.external (0x20c040 + BitVec.ofNat 64 (d+i))).isSome = true
    rw [initial_bytes im (d+i) (by omega)]
    rfl

theorem restore_init_inherited [Kernel.Proofs.NetworkConfig] [inst : Bindings] (s : RamState) (armed : IRQ.Armed s)
    (im : Immutable s.external) (pc : s.RIP = 0x2074c0) (rdi : s.GPR[7] = 0x20c040)
    (cr0 : s.CR0 = 0x80010033) (cr4 : s.CR4 = 0x620) :
    X86.Machine.step s = some (.next (initResult s)) := by
  have core : PrepRam.Core inst s := armed.model
  let bus : BusCpu := {s with external := ({ram := s.external,status := 0} : Uart.Bus)}
  have code : BytesAt s 0x2074c0 (fpBytes true) := restore_code.bytes (s := bus) im
  rw [← init_eq s]
  exact restore_step armed pc code (show 0x2074c0 + 4 ≤ 2^30 by decide) cr0 cr4 (linear48 core.machine.env)
    rdi (initial_mapping s core im) (initial_loaded im) (by decide) valid_initial

end Kernel.Proofs.Direct.FxState
