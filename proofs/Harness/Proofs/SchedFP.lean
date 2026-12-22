import Harness.Proofs.SchedVendor
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore false
namespace JobChannel.HTTPS.Agent.Low.SchedVendor
open Kernel.Spec
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs Kernel.Spec.Platform

def fxOffset (i : Fin 36) : Nat :=
  ([0,415,0,2,4,6,8,16,12,20,32,48,64,80,96,112,128,144,28,24,
    160,176,192,208,224,240,256,272,288,304,320,336,352,368,384,400] : List Nat)[i.val]!

private def fieldWidth (i : Fin 36) (padded : Bool) : Int :=
  match i.val with
  | 0 => 128 | 1 => 8 | 2 | 3 | 5 => 16
  | 4 => if padded then 16 else 8
  | 6 | 7 => 64
  | 8 | 9 => if padded then 32 else 16
  | 18 | 19 => 32
  | k => if k < 18 then (if padded then 128 else 80) else 128

def fxWidth (i : Fin 36) (r : BitVec 48) (p : BitVec 392) : Int :=
  fieldWidth i (match i.val with
    | 4 => Runtime.BitSlice.get r 47 1 == 1#1
    | 8 => Runtime.BitSlice.get r 46 1 == 1#1
    | 9 => Runtime.BitSlice.get r 45 1 == 1#1
    | k => Runtime.BitSlice.get p (((k : Int) - 10) * 49 + 48) 1 == 1#1)

theorem fxsave64_request (i : Fin 36) (base : BitVec 64) (r : BitVec 48) (p : BitVec 392) :
    Emulate_FXSAVE_Write_Request i.val true base 64 r p =
      .ok ⟨i.val, BitVec.add base (BitVec.ofNat 64 (fxOffset i)), fxWidth i r p⟩ := by
  let addr := BitVec.add base (BitVec.ofNat 64 (fxOffset i))
  refine Eq.trans (b := Except.ok ⟨i.val, BitVec.ofNat 64 (addr.extractLsb' 0 64).toNat, fxWidth i r p⟩) ?_ ?_
  · dsimp only [addr]
    finite_cases i <;> rfl
  · have hz : BitVec.ofNat 64 (addr.extractLsb' 0 64).toNat = addr := by simp
    rw [hz]

theorem fxsave64_request_bounds (i : Fin 36) (base : BitVec 64)
    (r : BitVec 48) (p : BitVec 392) :
    ∃ w : Int, Emulate_FXSAVE_Write_Request i.val true base 64 r p =
      .ok ⟨i.val, BitVec.add base (BitVec.ofNat 64 (fxOffset i)), w⟩ ∧
      0 < w ∧ w % 8 = 0 ∧ fxOffset i + w.toNat / 8 ≤ 416 := by
  refine ⟨fxWidth i r p, fxsave64_request i base r p, ?_⟩
  exact (by decide : ∀ (j : Fin 36) (b : Bool), 0 < fieldWidth j b ∧
    fieldWidth j b % 8 = 0 ∧ fxOffset j + (fieldWidth j b).toNat / 8 ≤ 416) i _

def Keeps {α : Type} (P : Cpu → Prop) (op : Runtime.SpecM X86.Exception Cpu α) : Prop :=
  ∀ s t v, P s → op.run s = (.ok v, t) → P t

namespace Keeps

private theorem of_state {α : Type} {P : Cpu → Prop} {op : Runtime.SpecM X86.Exception Cpu α}
    (h : ∀ s, (op.run s).2 = s) : Keeps P op := by
  intro s t x hp he
  have eq := h s
  rw [he] at eq
  change t = s at eq
  exact eq ▸ hp

private theorem bind {α β : Type} {P : Cpu → Prop}
    {op : Runtime.SpecM X86.Exception Cpu α} {k : α → Runtime.SpecM X86.Exception Cpu β}
    (h : Keeps P op) (hk : ∀ x, Keeps P (k x)) : Keeps P (op >>= k) := by
  intro s t v hp he
  cases ha : op.run s with
  | mk res u =>
    cases res with
    | error e => rw [specM_bind_run_error _ _ ha] at he; cases he
    | ok x => exact hk x u t v (h s u x hp ha) ((specM_bind_run _ _ ha).symm.trans he)

private theorem forIn {α β : Type} {P : Cpu → Prop} (xs : List α)
    (body : α → β → Runtime.SpecM X86.Exception Cpu (ForInStep β))
    (h : ∀ i x, Keeps P (body i x)) (x : β) :
    Keeps P (ForIn.forIn xs x body) := by
  induction xs generalizing x with
  | nil => exact of_state fun _ => rfl
  | cons i xs ih =>
    simp only [List.forIn_cons]
    apply bind (h i x)
    intro y
    cases y with
    | done => exact of_state fun _ => rfl
    | yield x => exact ih x

private theorem ite {α : Type} {P : Cpu → Prop} {c : Prop} [Decidable c]
    {a b : Runtime.SpecM X86.Exception Cpu α}
    (ha : c → Keeps P a) (hb : ¬c → Keeps P b) : Keeps P (if c then a else b) := by
  split <;> first | apply ha ‹_› | apply hb ‹_›

end Keeps

abbrev WriteWithin [Bindings] (P : Cpu → Prop) (seg : Segment) (base : BitVec 64) :=
  ∀ (d n : Nat), d + n / 8 ≤ 416 → ∀ v : BitVec n,
    Keeps P (Logical_Mem_Write (size := n) seg (base + BitVec.ofNat 64 d) v
      .Normal_Alignment false false .Memory_Type_Unknown false)

private theorem physicalOnly {P : Cpu → Prop} (i : Int) : Keeps P (FP87.get i) := by
  apply Keeps.of_state; intro s
  unfold FP87.get Runtime.Array.get
  split <;> rfl

private theorem zmmOnly {P : Cpu → Prop} (i : Int) : Keeps P (ZMM.get i) := by
  apply Keeps.of_state; intro s
  unfold ZMM.get Runtime.Array.get
  split <;> rfl

private theorem tagOnly {P : Cpu → Prop} : Keeps P FP87.Calculate_Abridged_Tag_Word := by
  unfold FP87.Calculate_Abridged_Tag_Word
  refine Keeps.bind ?_ ?_
  · apply Keeps.forIn
    intro _ _; exact Keeps.of_state fun _ => rfl
  · intro bits
    unfold Runtime.InitializedBits.read
    refine Keeps.bind ?_ ?_
    · exact Keeps.of_state fun _ => rfl
    intro _
    split <;> exact Keeps.of_state fun _ => rfl

private theorem keepsAssert {P : Cpu → Prop} (b : Bool) :
    Keeps P (Runtime.assert b) := by cases b <;> exact Keeps.of_state fun _ => rfl

private theorem keepsLift {α : Type} {P : Cpu → Prop} (v : Except (Runtime.Error Empty) α) :
    Keeps P (liftM v) := Keeps.of_state fun _ => rfl

private theorem liftOk {α : Type} (v : α) :
    (liftM (Except.ok v : Except (Runtime.Error Empty) α) : Runtime.SpecM X86.Exception Cpu α) =
      pure v := rfl

open Lean Meta Elab Tactic in
local elab "arch_action_head " name:ident : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  let_expr Keeps _ _ act := goal | throwError "expected a Keeps goal"
  let act ← whnfCore act
  let wanted ← resolveGlobalConstNoOverload name
  unless act.isAppOf wanted do throwError "expected {wanted}, found {act.getAppFn.constName?}"

set_option maxHeartbeats 1100000 in
theorem fxsave64_transfer_frame [Bindings] (P : Cpu → Prop) (seg : Segment)
    (base : BitVec 64) (first last : Address_Translation) (r : BitVec 48)
    (p : BitVec 392) (fields : BitVec 2) (order : BitVec 216)
    (probeFirst : Keeps P (Translate_Linear_To_Physical.interpreted first .Memory_Write))
    (probeLast : Keeps P (Translate_Linear_To_Physical.interpreted last .Memory_Write))
    (write : WriteWithin P seg base) :
    Keeps P (Emulate_FXSAVE_Write_Transfer true seg base 64 first last r p fields order) := by
  unfold Emulate_FXSAVE_Write_Transfer
  rw [assert_of_true (c := ((64 : Int) == 16 || (64 : Int) == 32 || (64 : Int) == 64)) (by decide), pure_bind]
  refine Keeps.bind ?_ (fun _ => Keeps.of_state fun _ => rfl)
  apply Keeps.forIn
  intro pos acc
  dsimp only
  generalize hi : Runtime.Unsigned (Runtime.BitSlice.get order (pos * 6) 6) = idx
  by_cases le : idx ≤ 35
  · have hz : 0 ≤ idx := hi ▸ Int.natCast_nonneg _
    let i : Fin 36 := ⟨idx.toNat, by omega⟩
    have he : idx = (i.val : Int) := (Int.toNat_of_nonneg hz).symm
    rw [assert_of_true (decide_eq_true le), pure_bind, he, fxsave64_request i base r p]
    simp only [liftOk, pure_bind, ↓reduceIte]
    refine Keeps.bind (keepsLift _) ?_
    intro enabled
    cases enabled
    · exact Keeps.of_state fun _ => rfl
    simp only [↓reduceIte]
    by_cases h1 : i.val = 1
    · simp only [h1]; change Keeps P (Translate_Linear_To_Physical.interpreted last .Memory_Write >>= _)
      exact Keeps.bind probeLast (fun _ => Keeps.of_state fun _ => rfl)
    have bounded := (by decide : ∀ j : Fin 36, j.val ≠ 1 → fxOffset j + 16 ≤ 416) i h1
    have store {n : Nat} (hn : n ≤ 128) (v : BitVec n) :
        Keeps P (Logical_Mem_Write (size := n) seg (BitVec.add base (BitVec.ofNat 64 (fxOffset i))) v
          .Normal_Alignment false false .Memory_Type_Unknown false) :=
      write _ n (by omega) v
    have cpuid : Keeps P CPUID_FCS_FDS_DEPRECATION := Keeps.of_state fun st =>
      (readCPUIDFeature_readOnly Bindings.processor.cpuid CPUID_FCS_FDS_DEPRECATION_Encoding st).1
    repeat' first
      | (first | arch_action_head Bind.bind | arch_action_head bind); refine Keeps.bind ?_ (fun _ => ?_)
      | arch_action_head _root_.ite; refine Keeps.ite (fun _ => ?_) (fun _ => ?_)
      | arch_action_head Translate_Linear_To_Physical.interpreted; first | with_reducible exact probeFirst | with_reducible exact probeLast
      | arch_action_head Logical_Mem_Write; apply store; decide
      | arch_action_head CPUID_FCS_FDS_DEPRECATION; exact cpuid
      | arch_action_head FP87.Calculate_Abridged_Tag_Word; exact tagOnly
      | arch_action_head FP87.get; exact physicalOnly _
      | arch_action_head ZMM.get; exact zmmOnly _
      | arch_action_head Runtime.assert; exact keepsAssert _
      | arch_action_head Runtime.requireSliceLow; unfold Runtime.requireSliceLow
      | (first | arch_action_head MonadState.get | arch_action_head MonadStateOf.get
               | arch_action_head pure | arch_action_head Pure.pure | arch_action_head liftM
               | arch_action_head Std.Bits.Zero | arch_action_head FP87_Status.TOP); exact Keeps.of_state fun _ => rfl
  · intro s t v hp run
    rw [show decide (idx ≤ 35) = false from decide_eq_false le] at run
    cases run

structure SaveFrame (start : Cpu) (physical : BitVec 64) (t : Cpu) : Prop where
  cpu : t = {start with external := t.external, oracle := t.oracle, traceEventsRev := t.traceEventsRev}
  byte : ∀ q : BitVec 64, (∀ j : Nat, j < 416 → physical + BitVec.ofNat 64 j ≠ q) →
    t.external.ram[q]? = start.external.ram[q]?
  live : ∀ x : BitVec 64, (start.external.ram[x]?).isSome → (t.external.ram[x]?).isSome
  quiet : t.external.writesRev = start.external.writesRev

private theorem SaveFrame.store {start st : Cpu} {physical : BitVec 64}
    (frame : SaveFrame start physical st) (low : physical.toNat + 416 ≤ ceiling) (d n : Nat) (v : BitVec n) (fits : d + n/8 ≤ 416)
    (o : Runtime.Oracle) (trace : List (String × String)) :
    SaveFrame start physical {st with
      external := memStore st.external (physical + BitVec.ofNat 64 d) v
      oracle := o
      traceEventsRev := trace} := by
  constructor
  · exact congrArg (fun u : Cpu => {u with
      oracle := o
      traceEventsRev := trace
      external := memStore st.external (physical + BitVec.ofNat 64 d) v}) frame.cpu
  · intro q outside
    change (memStore st.external _ v).ram[q]? = _
    rw [store_ram]
    refine (memStore_getElem?_of_ne _ _ _ _ ?_).trans (frame.byte q outside)
    intro k hk
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact outside (d+k) (by omega)
  · intro x live
    change ((memStore st.external _ v).ram[x]?).isSome
    rw [store_ram]
    exact memStore_isSome _ _ _ _ (frame.live x live)
  · refine Eq.trans (store_quiet st.external _ v ?_) frame.quiet
    intro i hi
    rw [BitVec.add_assoc, ←BitVec.ofNat_add]
    unfold ceiling at low ⊢
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega

private theorem modeKeeps {P : Cpu → Prop} : Keeps P In_64Bit_Mode :=
  Keeps.of_state fun s => congrArg Prod.snd (in64BitMode_run_of_cs_lma_eq (s := s) (t := s) rfl rfl)

local macro "frame_action" : tactic => `(tactic| first
  | (first | arch_action_head Bind.bind | arch_action_head bind); refine Keeps.bind ?_ (fun _ => ?_)
  | arch_action_head _root_.ite; refine Keeps.ite (fun _ => ?_) (fun _ => ?_)
  | (first | arch_action_head forIn | arch_action_head ForIn.forIn); apply Keeps.forIn; intro _ _
  | arch_action_head Runtime.assert; exact keepsAssert _
  | arch_action_head Runtime.requireSliceLow; unfold Runtime.requireSliceLow
  | arch_action_head In_64Bit_Mode; exact modeKeeps
  | arch_action_head liftM; exact keepsLift _
  | (first | arch_action_head MonadState.get | arch_action_head MonadStateOf.get
           | arch_action_head pure | arch_action_head Pure.pure
           | arch_action_head Std.Bits.Zero | arch_action_head X86.CR4.OSFXSR
           | arch_action_head Select_FXSAVE_Reserved_Header | arch_action_head Select_FXSAVE_Reserved_Slot
           | arch_action_head Select_FXSAVE_Fields | arch_action_head Select_FXSAVE_Schedule_Domain
           | arch_action_head Select_FXSAVE_Write_Swap); exact Keeps.of_state fun _ => rfl)

theorem fxsave64_plan_frame [Bindings] (P : Cpu → Prop) (seg : Segment) (base : BitVec 64)
    (check : Keeps P (Emulate_FXSAVE_Initial_Addresses true seg base 64)) :
    Keeps P (Emulate_FXSAVE_Write_Plan true seg base 64) := by
  unfold Emulate_FXSAVE_Write_Plan Emulate_FXSAVE_Write_Order
  repeat' first
    | arch_action_head Emulate_FXSAVE_Initial_Addresses; exact check
    | frame_action
    | split

structure SaveMapping [Bindings] (seg : Segment) (base physical : BitVec 64)
    (start : Cpu) : Prop where
  initial : Keeps (SaveFrame start physical) (Emulate_FXSAVE_Initial_Addresses true seg base 64)
  probe : ∀ l, Keeps (SaveFrame start physical) (Translate_Linear_To_Physical.interpreted l .Memory_Write)
  store : ∀ (d n : Nat), d + n / 8 ≤ 416 → ∀ (v : BitVec n) (st t : Cpu),
    SaveFrame start physical st →
    (Logical_Mem_Write (size := n) seg (base + BitVec.ofNat 64 d) v
      .Normal_Alignment false false .Memory_Type_Unknown false).run st = (.ok (), t) →
    ∃ o trace, t = { st with
      external := memStore st.external (physical + BitVec.ofNat 64 d) v
      oracle := o
      traceEventsRev := trace }

theorem ctx_save_fp_frame [Bindings] [m : MemoryModel Uart.Bus] (rip0 physical : BitVec 64)
    (s t : Cpu) (entry : s.RIP = rip0) (h : ReadyToStep s)
    (hem : s.CR0.extractLsb' 2 1 = 0#1) (hts : s.CR0.extractLsb' 3 1 = 0#1)
    (fx : Prelude.ReportsCPUFeature Bindings.processor s CPUID_FXSR_Encoding true)
    (code : BytesAt s rip0 (fpBytes false)) (limit : rip0.toNat + 4 ≤ m.limit)
    (low : physical.toNat + 416 ≤ ceiling)
    (mapping : SaveMapping (nullDataSegment s.DS) s.GPR[7] physical (transferInput s 4))
    (success : (fpTransfer false s).run (transferInput s 4) = (.ok (), t)) :
    SaveFrame (transferInput s 4) physical t ∧
      X86.Machine.step s = some (.next (finishStep (finishDecoded false t))) := by
  let P := SaveFrame (transferInput s 4) physical
  have write : WriteWithin P (nullDataSegment s.DS) s.GPR[7] := by
    intro d n fits v st u _ frame run
    obtain ⟨o,tr,rfl⟩ := mapping.store d n fits v st u frame run
    exact frame.store low d n v fits o tr
  have all : Keeps P (fpTransfer false s) := by
    unfold fpTransfer Instructions.Operations.FXSAVE
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Keeps.bind (keepsAssert _) (fun _ => ?_)
    refine Keeps.bind (fxsave64_plan_frame P _ _ mapping.initial) ?_
    rintro ⟨first,last,r,p,fields,order⟩
    exact fxsave64_transfer_frame P _ _ first last r p fields order (mapping.probe _) (mapping.probe _) write
  have frame := all _ _ _ ⟨rfl,fun _ _ => rfl,fun _ h => h,rfl⟩ success
  have hm : In64BitMode t := in64BitMode_of_flatCode64
    ((congrArg State.CS frame.cpu).symm ▸ h.cpu.cs)
    ((congrArg (fun u : Cpu => u.IA32_EFER.LMA) frame.cpu).trans h.cpu.efer.lma)
  exact ⟨frame, ctx_fp_step_of_transfer rip0 s t false entry h hem hts (fun _ => fx) code limit success hm⟩

def restoreProjection (origin t : Cpu) : Cpu :=
  { t with
    oracle := origin.oracle
    traceEventsRev := origin.traceEventsRev
    FP87 := origin.FP87
    FP87_Control := origin.FP87_Control
    FP87_Status := origin.FP87_Status
    FP87_Tag_Word := origin.FP87_Tag_Word
    FP87_FOP := origin.FP87_FOP
    FP87_FIP := origin.FP87_FIP
    FP87_FDP := origin.FP87_FDP
    FP87_FCS := origin.FP87_FCS
    FP87_FDS := origin.FP87_FDS
    MXCSR := origin.MXCSR
    ZMM := origin.ZMM }

def RestoreFrame (origin t : Cpu) : Prop := restoreProjection origin t = origin

private theorem keepsModify {P : Cpu → Prop} (f : Cpu → Cpu)
    (hf : ∀ s, P s → P (f s)) : Keeps P (modify f) := by
  intro s t v hp he
  change (Except.ok (), f s) = (Except.ok v, t) at he
  have eq : f s = t := congrArg Prod.snd he
  rw [← eq]; exact hf s hp

structure RestoreMapping [Bindings] (seg : Segment) (base : BitVec 64) (origin : Cpu) : Prop where
  linear : ∀ cs, Keeps (RestoreFrame origin) (Compute_Linear_Address seg base cs)
  lastByte : ∀ addr, Keeps (RestoreFrame origin) (Check_Logical_Address_Is_Readable seg addr 8)
  load : ∀ addr n, Keeps (RestoreFrame origin) (Logical_Mem_Read seg addr n .Memory_Read .Normal_Alignment false)

private theorem expandTagOnly {P : Cpu → Prop} (v : BitVec 8) :
    Keeps P (FP87.Expand_Abridged_Tag_Word v) := by
  unfold FP87.Expand_Abridged_Tag_Word Runtime.InitializedBits.read
  repeat' first
    | frame_action
    | arch_action_head FP87.get; exact physicalOnly _
    | exact Keeps.of_state fun _ => rfl

private theorem arraySetOnly {α : Type} {size : Int} {P : Cpu → Prop}
    (values : Runtime.Array size α) (index : Int) (value : α) :
    Keeps P (Runtime.Array.set values index value) := by
  unfold Runtime.Array.set
  split <;> exact Keeps.of_state fun _ => rfl

theorem fxrstor64_transfer_frame [Bindings] (seg : Segment) (base : BitVec 64) (origin : Cpu)
    (mapping : RestoreMapping seg base origin) :
    Keeps (RestoreFrame origin) (Instructions.Operations.FXRSTOR true seg base 64) := by
  unfold Instructions.Operations.FXRSTOR ST_write XMM_write FP87.Process_Exceptions
    FP87.set ZMM.set FP87_Control.setRESERVED_ONE FP87_Control.setRESERVED_ZERO
    FP87_Status.setES FP87_Status.setB FP87_FDP.assign FP87_FIP.assign FP87_FCS.assign FP87_FDS.assign
    FP87_Status.setException_Flags FP87_Tag_Word.assign
  repeat' first
    | frame_action
    | arch_action_head Compute_Linear_Address; exact mapping.linear _
    | arch_action_head Check_Logical_Address_Is_Readable; exact mapping.lastByte _
    | arch_action_head Logical_Mem_Read; exact mapping.load _ _
    | arch_action_head FP87.Expand_Abridged_Tag_Word; exact expandTagOnly _
    | arch_action_head Runtime.Array.set; exact arraySetOnly _ _ _
    | arch_action_head ZMM.get; exact zmmOnly _
    | arch_action_head modify; refine keepsModify _ (fun _ h => h)
    | exact Keeps.of_state fun _ => rfl

theorem ctx_restore_fp_frame [Bindings] [m : MemoryModel Uart.Bus] (rip0 : BitVec 64)
    (s t : Cpu) (entry : s.RIP = rip0) (h : ReadyToStep s)
    (hem : s.CR0.extractLsb' 2 1 = 0#1) (hts : s.CR0.extractLsb' 3 1 = 0#1)
    (code : BytesAt s rip0 (fpBytes true)) (limit : rip0.toNat + 4 ≤ m.limit)
    (mapping : RestoreMapping (nullDataSegment s.DS) s.GPR[7] (transferInput s 4))
    (success : (fpTransfer true s).run (transferInput s 4) = (.ok (), t)) :
    RestoreFrame (transferInput s 4) t ∧ t.external = s.external ∧
      X86.Machine.step s = some (.next (finishStep (finishDecoded false t))) := by
  have frame := fxrstor64_transfer_frame _ _ _ mapping (transferInput s 4) t () (by rfl) success
  have hm : In64BitMode t := in64BitMode_of_flatCode64
    ((congrArg State.CS frame).symm ▸ h.cpu.cs)
    ((congrArg (fun u : Cpu => u.IA32_EFER.LMA) frame).trans h.cpu.efer.lma)
  exact ⟨frame, congrArg (a₁ := restoreProjection (transferInput s 4) t) (a₂ := transferInput s 4) (fun v => v.external) frame,
    ctx_fp_step_of_transfer rip0 s t true entry h hem hts (by simp) code limit success hm⟩

end JobChannel.HTTPS.Agent.Low.SchedVendor
