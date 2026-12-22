import Kernel.Proofs.UserAccessMoves
import Kernel.Proofs.UserInstrOperandState
import Kernel.Proofs.UserInstrVex
import X86Proofs.Step.Decode.Legacy0

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {i : Fin 16} {s : BusCpu} {c : Instruction_Context}

def MoffsNext (ip next : Addr) : Prop := ∃ k : Nat, k ≤ 8 ∧ next = ip + BitVec.ofNat 64 k

theorem lamCanonical (ea : Addr) : ∃ v, LAM_Canonicalize_Effective_Address ea = .ok v := by
  have pos : ∃ b, Is_Canonical_Wrt_Position ea 49 = .ok b := by
    change ∃ b, ((if BitVec.extractLsb' 48 1 ea == (0 : BitVec 1)
      then Except.ok (BitVec.extractLsb' 49 15 ea == (0 : BitVec 15))
      else Except.ok (BitVec.extractLsb' 49 15 ea == BitVec.allOnes 15)) :
        Except (Runtime.Error Empty) Bool) = Except.ok b
    split
    · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
  obtain ⟨b,hb⟩ := pos
  unfold LAM_Canonicalize_Effective_Address
  rw [hb]
  cases b
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩

namespace Prefix

def MoffsOK (c : Instruction_Context) (ip : Addr) (v : Segment × Addr × Addr) : Prop :=
  v.1 = effSegment c c.segment ∧ MoffsNext ip v.2.2

variable [inst : Bindings] {t u : BusCpu} {ip : Addr}

theorem moffsError {a : Int} (size : a = 32 ∨ a = 64) (mode : c.is_mode64 = true)
    {e : Error} (fetch : (Mem_Fetch ip a).run t = (.error e,u)) :
    (Direct_Memory_Offset a c ip : SM (Segment × Addr × Addr)).run t = (.error e,u) := by
  have seg := getEffectiveSegment_run_eff c c.segment mode
  rcases size with rfl | rfl
  · unfold Direct_Memory_Offset
    spec_run_until [Get_Effective_Segment => seg]
    exact specM_bind_run_error _ _ fetch
  · unfold Direct_Memory_Offset
    spec_run_until [Get_Effective_Segment => seg]
    exact specM_bind_run_error _ _ fetch

theorem moffsRun32 (mode : c.is_mode64 = true) {x : Runtime.Bits 32} {lam : Bool}
    (fetch : (Mem_Fetch ip 32).run t = (.ok x,u))
    (cpu : (CPUID_LAM : SM Bool).run u = (.ok lam,u)) :
    (Direct_Memory_Offset 32 c ip : SM (Segment × Addr × Addr)).run t =
      (.ok (effSegment c c.segment,BitVec.ofNat 64 x.toNat,ip + BitVec.ofNat 64 4),u) := by
  have seg := getEffectiveSegment_run_eff c c.segment mode
  unfold Direct_Memory_Offset
  spec_run [Get_Effective_Segment => seg, Mem_Fetch => fetch, CPUID_LAM => cpu]

theorem moffsRun64 (mode : c.is_mode64 = true) {x : Runtime.Bits 64}
    (fetch : (Mem_Fetch ip 64).run t = (.ok x,u))
    (cpu : (CPUID_LAM : SM Bool).run u = (.ok false,u)) :
    (Direct_Memory_Offset 64 c ip : SM (Segment × Addr × Addr)).run t =
      (.ok (effSegment c c.segment,BitVec.ofNat 64 x.toNat,ip + BitVec.ofNat 64 8),u) := by
  have seg := getEffectiveSegment_run_eff c c.segment mode
  unfold Direct_Memory_Offset
  spec_run [Get_Effective_Segment => seg, Mem_Fetch => fetch, CPUID_LAM => cpu]

theorem moffsRun64Kept (mode : c.is_mode64 = true) {x : Runtime.Bits 64}
    (fetch : (Mem_Fetch ip 64).run t = (.ok x,u))
    (cpu : (CPUID_LAM : SM Bool).run u = (.ok true,u))
    (off : (X86.Config.Feature_LAM_Moffs_Displacement : Bool) = false) :
    (Direct_Memory_Offset 64 c ip : SM (Segment × Addr × Addr)).run t =
      (.ok (effSegment c c.segment,BitVec.ofNat 64 x.toNat,ip + BitVec.ofNat 64 8),u) := by
  have seg := getEffectiveSegment_run_eff c c.segment mode
  unfold Direct_Memory_Offset
  spec_run [Get_Effective_Segment => seg, Mem_Fetch => fetch, CPUID_LAM => cpu]
  try dsimp only
  split
  next yes =>
    exact absurd ((show (X86.Config.Feature_LAM_Moffs_Displacement : Bool) = true
      from yes).symm.trans off) (by decide)
  next =>
    spec_run []

theorem moffsRun64Canonical (mode : c.is_mode64 = true) {x : Runtime.Bits 64} {v : Addr}
    (fetch : (Mem_Fetch ip 64).run t = (.ok x,u))
    (cpu : (CPUID_LAM : SM Bool).run u = (.ok true,u))
    (on : (X86.Config.Feature_LAM_Moffs_Displacement : Bool) = true)
    (canon : LAM_Canonicalize_Effective_Address (BitVec.ofNat 64 x.toNat) = .ok v) :
    (Direct_Memory_Offset 64 c ip : SM (Segment × Addr × Addr)).run t =
      (.ok (effSegment c c.segment,v,ip + BitVec.ofNat 64 8),u) := by
  have seg := getEffectiveSegment_run_eff c c.segment mode
  unfold Direct_Memory_Offset
  spec_run [Get_Effective_Segment => seg, Mem_Fetch => fetch, CPUID_LAM => cpu]
  try dsimp only
  split
  next =>
    spec_run [LAM_Canonicalize_Effective_Address => canon]
  next no =>
    exact absurd on no

theorem moffs (d : DecoderState inst i s) (legacy : Legacy s c) (n : Nat) (ip : Addr) :
    OperandRead i s n (Direct_Memory_Offset c.address_size c ip) (MoffsOK c ip) := by
  have mode := legacy.1.1.1
  obtain ⟨lam,hlam⟩ := d.hardware.machine.env.features s CPUID_LAM_Encoding
  have cpuid : ∀ z, Variant i s z → ∀ k,
      (CPUID_LAM : SM Bool).run (afterFetches z k) = (.ok lam,afterFetches z k) := by
    intro z v k
    have h := reportsCPUFeature_of_sameControls (v.same k) hlam
    first
    | exact readCPUIDFeature_run h
    | (unfold CPUID_LAM; exact readCPUIDFeature_run h)
  have fault (a : Int) (size : a = 32 ∨ a = 64) (h : c.address_size = a)
      (rd : Reads i s n (Mem_Fetch ip a)) (ok : ∀ x j, (∀ z, Variant i s z →
        (Mem_Fetch ip a).run (afterFetches z n) = (.ok x,afterFetches z j)) →
        OperandRead i s n (Direct_Memory_Offset c.address_size c ip) (MoffsOK c ip)) :
      OperandRead i s n (Direct_Memory_Offset c.address_size c ip) (MoffsOK c ip) := by
    obtain ⟨r,j,f,run⟩ := rd
    cases r with
    | ok x => exact ok x j run
    | error e =>
      refine ⟨.error e,j,(fun _ eq => by cases eq; exact f e rfl),(fun _ eq => by cases eq),?_⟩
      intro z v
      rw [h]
      exact moffsError size mode (run z v)
  rcases legacy.address with h | h
  · refine fault 32 (.inl rfl) h (d.fetch ip 32 (by decide)) ?_
    intro x j run
    refine ⟨.ok (effSegment c c.segment,BitVec.ofNat 64 x.toNat,ip + BitVec.ofNat 64 4),j,
      (fun _ eq => by cases eq),?_,?_⟩
    · intro y eq
      cases eq
      exact ⟨rfl,4,by decide,rfl⟩
    · intro z v
      rw [h]
      exact moffsRun32 mode (run z v) (cpuid z v j)
  · refine fault 64 (.inr rfl) h (d.fetch ip 64 (by decide)) ?_
    intro x j run
    cases lam with
    | false =>
      refine ⟨.ok (effSegment c c.segment,BitVec.ofNat 64 x.toNat,ip + BitVec.ofNat 64 8),j,
        (fun _ eq => by cases eq),?_,?_⟩
      · intro y eq
        cases eq
        exact ⟨rfl,8,by decide,rfl⟩
      · intro z v
        rw [h]
        exact moffsRun64 mode (run z v) (cpuid z v j)
    | true =>
      cases hc : (X86.Config.Feature_LAM_Moffs_Displacement : Bool) with
      | false =>
        refine ⟨.ok (effSegment c c.segment,BitVec.ofNat 64 x.toNat,ip + BitVec.ofNat 64 8),j,
          (fun _ eq => by cases eq),?_,?_⟩
        · intro y eq
          cases eq
          exact ⟨rfl,8,by decide,rfl⟩
        · intro z v
          rw [h]
          exact moffsRun64Kept mode (run z v) (cpuid z v j) hc
      | true =>
        obtain ⟨w,hw⟩ := lamCanonical (BitVec.ofNat 64 x.toNat)
        refine ⟨.ok (effSegment c c.segment,w,ip + BitVec.ofNat 64 8),j,
          (fun _ eq => by cases eq),?_,?_⟩
        · intro y eq
          cases eq
          exact ⟨rfl,8,by decide,rfl⟩
        · intro z v
          rw [h]
          exact moffsRun64Canonical mode (run z v) (cpuid z v j) hc hw

end Prefix

theorem Canonical.afterMoffs {ip next : Addr} (low : ip.toNat < 2^46)
    (adv : MoffsNext (BitVec.add ip 1#64) next) : Canonical next := by
  obtain ⟨k,h,rfl⟩ := adv
  have hc := Canonical.next low (k := 1+k) (by omega)
  rw [BitVec.ofNat_add,← BitVec.add_assoc] at hc
  exact hc

end Kernel.Proofs.Direct.UserInstr

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open UserInstr.Prefix (SM Variant)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false
set_option pp.maxSteps 350

variable {i : Fin 16} {s : BusCpu} {n : Nat} {w : Int} {α : Type}

theorem GprOnly.al (v : BitVec 8) : GprOnly (AL_write v) := by
  intro s
  refine ⟨Vector.set s.GPR (gprIndex 0) (mergeGPR 8 v s.GPR[gprIndex 0]),?_⟩
  intro z _ eq
  rw [alWrite_run,eq]

theorem GprOnly.rax (width : MoveWidth w) (v : Runtime.Bits w) :
    GprOnly (Write_RAX (size := w) v) := by
  intro s
  refine ⟨Vector.set s.GPR (gprIndex 0) (mergeGPR w.toNat v s.GPR[gprIndex 0]),?_⟩
  intro z _ eq
  rw [writeRAX_run _ _ width _,eq]

namespace MoveStep

theorem frozen (b : SM α) (k : α → SM Unit) (x : α)
    (ok : ∀ z, Variant i s z → b.run (afterFetches z n) = (.ok x,afterFetches z n))
    (rest : MoveStep i s n (k x)) : MoveStep i s n (b >>= k) :=
  rest.lift (fun z v => specM_bind_run _ _ (ok z v))

theorem al (k : BitVec 8 → SM Unit) (rest : ∀ x, MoveStep i s n (k x)) :
    MoveStep i s n (AL >>= k) := by
  refine (rest (s.GPR[gprIndex 0].setWidth 8)).lift ?_
  intro z hz
  rw [specM_bind_run _ _ (al_run _),hz.gpr]

variable [inst : Bindings] {c : Instruction_Context} {ip : Addr}

theorem moffsLoad8 (d : UserInstr.DecoderState inst i s) (extra : UserInstr.OperandState s)
    (legacy : UserInstr.Prefix.Legacy s c) (can : ∀ p, UserInstr.MoffsNext ip p → UserInstr.Canonical p) :
    MoveStep i s n (Instructions.MOV_AL_MEMb ip c) := by
  unfold Instructions.MOV_AL_MEMb
  refine bind _ _ (UserInstr.Prefix.moffs d legacy n ip) ?_
  rintro ⟨seg,off,p⟩ j ⟨hseg,adv⟩
  have same : seg = effSegment c c.segment := hseg
  subst same
  refine relative legacy false off p _ ?_
  intro addr
  obtain ⟨a,hs⟩ := effectiveMoffs extra.data d.ready.segments legacy.1 addr
  have h := (moveAccess d).after j
  refine guard _ _ ?_
  refine guard (c.lock_prefix_present = true) _ ?_
  refine loadWidth h hs (w := 8) (.inl rfl) .Memory_Read (.inl rfl)
    false (by simp) extra.off p (can p adv) _ ?_
  intro y
  refine StackRun.move (w := 8) (.inl rfl) y _ ?_
  exact GprOnly.stack (h.load.next p) (GprOnly.al _)

theorem moffsLoad (d : UserInstr.DecoderState inst i s) (extra : UserInstr.OperandState s)
    (legacy : UserInstr.Prefix.Legacy s c) (can : ∀ p, UserInstr.MoffsNext ip p → UserInstr.Canonical p) :
    MoveStep i s n (Instructions.MOV_OrAX_MEMv ip c) := by
  unfold Instructions.MOV_OrAX_MEMv
  refine bind _ _ (UserInstr.Prefix.moffs d legacy n ip) ?_
  rintro ⟨seg,off,p⟩ j ⟨hseg,adv⟩
  have same : seg = effSegment c c.segment := hseg
  subst same
  refine relative legacy false off p _ ?_
  intro addr
  obtain ⟨a,hs⟩ := effectiveMoffs extra.data d.ready.segments legacy.1 addr
  have h := (moveAccess d).after j
  refine guard (c.lock_prefix_present = true) _ ?_
  refine loadWidth h hs (.inr legacy.operand) .Memory_Read (.inl rfl)
    false (by simp) extra.off p (can p adv) _ ?_
  intro y
  refine StackRun.move (.inr legacy.operand) y _ ?_
  exact GprOnly.stack (h.load.next p) (GprOnly.rax (.inr legacy.operand) _)

theorem moffsStore8 (d : UserInstr.DecoderState inst i s) (extra : UserInstr.OperandState s)
    (legacy : UserInstr.Prefix.Legacy s c) (can : ∀ p, UserInstr.MoffsNext ip p → UserInstr.Canonical p) :
    MoveStep i s n (Instructions.MOV_MEMb_AL ip c) := by
  unfold Instructions.MOV_MEMb_AL
  refine bind _ _ (UserInstr.Prefix.moffs d legacy n ip) ?_
  rintro ⟨seg,off,p⟩ j ⟨hseg,adv⟩
  have same : seg = effSegment c c.segment := hseg
  subst same
  refine al _ ?_
  intro src
  refine relative legacy false off p _ ?_
  intro addr
  obtain ⟨a,hs⟩ := effectiveMoffs extra.data d.ready.segments legacy.1 addr
  have h := (moveAccess d).after j
  refine guard _ _ ?_
  refine guard (c.lock_prefix_present = true) _ ?_
  refine next p _ (can p adv) ?_
  refine StackRun.move (w := 8) (.inl rfl) src _ ?_
  exact StackRun.store (h.next p) hs (w := 8) (.inl rfl) src false

theorem moffsStore (d : UserInstr.DecoderState inst i s) (extra : UserInstr.OperandState s)
    (legacy : UserInstr.Prefix.Legacy s c) (can : ∀ p, UserInstr.MoffsNext ip p → UserInstr.Canonical p) :
    MoveStep i s n (Instructions.MOV_MEMv_OrAX ip c) := by
  unfold Instructions.MOV_MEMv_OrAX
  refine bind _ _ (UserInstr.Prefix.moffs d legacy n ip) ?_
  rintro ⟨seg,off,p⟩ j ⟨hseg,adv⟩
  have same : seg = effSegment c c.segment := hseg
  subst same
  have hi : decide (c.operand_size ≤ 64) = true :=
    decide_eq_true (by rcases legacy.operand with h | h | h <;> omega)
  have lo : decide (0 ≤ c.operand_size) = true :=
    decide_eq_true (by rcases legacy.operand with h | h | h <;> omega)
  refine step _ _ () (fun z => by rw [assert_of_true hi]; rfl) ?_
  refine step _ _ () (fun z => by rw [assert_of_true lo]; rfl) ?_
  refine frozen _ _ s.GPR[gprIndex 0] (fun z hz => (rax_run _).trans (by rw [hz.gpr])) ?_
  refine step _ _ (Runtime.BitSlice.get s.GPR[gprIndex 0] 0 c.operand_size) (fun _ => rfl) ?_
  refine relative legacy false off p _ ?_
  intro addr
  obtain ⟨a,hs⟩ := effectiveMoffs extra.data d.ready.segments legacy.1 addr
  have h := (moveAccess d).after j
  refine guard _ _ ?_
  refine guard (c.lock_prefix_present = true) _ ?_
  refine next p _ (can p adv) ?_
  refine StackRun.move (.inr legacy.operand) _ _ ?_
  exact StackRun.store (h.next p) hs (.inr legacy.operand) _ false

end MoveStep

end Kernel.Proofs.Direct.UserAccess

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

theorem Opcode.moffs [inst : Bindings] {s : BusCpu} {i : Fin 16}
    {c : Instruction_Context} {ip : Addr} {x : BitVec 8} {n j : Nat} {keep : Bool}
    (op : Opcode i s false c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (hit : x ∈ [0xa0,0xa1,0xa2,0xa3]) :
    PathReplay i s := by
  have can : ∀ p, MoffsNext (BitVec.add ip 1#64) p → Canonical p :=
    fun _ adv => Canonical.afterMoffs (op.low d) adv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl
  · refine op.moveStep d (k := j)
      (UserAccess.MoveStep.moffsLoad8 d extra op.legacy can) ?_
    intro z v
    have m := d.mode.after v j
    have feat := features d.hardware.machine.env (afterFetches z j)
    have sel : Select_Legacy_0_Opcode_A0 c true 0 = .ok 1 := rfl
    have run : (Decode_Legacy_0_Opcode_A0 ip c).run (afterFetches z j) =
        (Instructions.MOV_AL_MEMb (BitVec.add ip 1#64) c).run (afterFetches z j) := by
      unfold Decode_Legacy_0_Opcode_A0
      decoder_select (afterFetches z j) m feat [] sel
      simp only [Int.reduceBEq,↓reduceIte]
      refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _
        (s := afterFetches z j) rfl).trans ?_
      exact specM_bind_pure_unit_run _ _
    exact (decodeLegacy0_run_of_opcodeA0 _ _ _ _ op.legacy.1.1.2.1 (op.read z v) m).trans
      (congrArg some run)
  · refine op.moveStep d (k := j)
      (UserAccess.MoveStep.moffsLoad d extra op.legacy can) ?_
    intro z v
    have m := d.mode.after v j
    have feat := features d.hardware.machine.env (afterFetches z j)
    have sel : Select_Legacy_0_Opcode_A1 c true 0 = .ok 1 := rfl
    have run : (Decode_Legacy_0_Opcode_A1 ip c).run (afterFetches z j) =
        (Instructions.MOV_OrAX_MEMv (BitVec.add ip 1#64) c).run (afterFetches z j) := by
      unfold Decode_Legacy_0_Opcode_A1
      decoder_select (afterFetches z j) m feat [] sel
      simp only [Int.reduceBEq,↓reduceIte]
      refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _
        (s := afterFetches z j) rfl).trans ?_
      exact specM_bind_pure_unit_run _ _
    exact (decodeLegacy0_run_of_opcodeA1 _ _ _ _ op.legacy.1.1.2.1 (op.read z v) m).trans
      (congrArg some run)
  · refine op.moveStep d (k := j)
      (UserAccess.MoveStep.moffsStore8 d extra op.legacy can) ?_
    intro z v
    have m := d.mode.after v j
    have feat := features d.hardware.machine.env (afterFetches z j)
    have sel : Select_Legacy_0_Opcode_A2 c true 0 = .ok 1 := rfl
    have run : (Decode_Legacy_0_Opcode_A2 ip c).run (afterFetches z j) =
        (Instructions.MOV_MEMb_AL (BitVec.add ip 1#64) c).run (afterFetches z j) := by
      unfold Decode_Legacy_0_Opcode_A2
      decoder_select (afterFetches z j) m feat [] sel
      simp only [Int.reduceBEq,↓reduceIte]
      refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _
        (s := afterFetches z j) rfl).trans ?_
      exact specM_bind_pure_unit_run _ _
    exact (decodeLegacy0_run_of_opcodeA2 _ _ _ _ op.legacy.1.1.2.1 (op.read z v) m).trans
      (congrArg some run)
  · refine op.moveStep d (k := j)
      (UserAccess.MoveStep.moffsStore d extra op.legacy can) ?_
    intro z v
    have m := d.mode.after v j
    have feat := features d.hardware.machine.env (afterFetches z j)
    have sel : Select_Legacy_0_Opcode_A3 c true 0 = .ok 1 := rfl
    have run : (Decode_Legacy_0_Opcode_A3 ip c).run (afterFetches z j) =
        (Instructions.MOV_MEMv_OrAX (BitVec.add ip 1#64) c).run (afterFetches z j) := by
      unfold Decode_Legacy_0_Opcode_A3
      decoder_select (afterFetches z j) m feat [] sel
      simp only [Int.reduceBEq,↓reduceIte]
      refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _
        (s := afterFetches z j) rfl).trans ?_
      exact specM_bind_pure_unit_run _ _
    exact (decodeLegacy0_run_of_opcodeA3 _ _ _ _ op.legacy.1.1.2.1 (op.read z v) m).trans
      (congrArg some run)

end Kernel.Proofs.Direct.UserInstr
