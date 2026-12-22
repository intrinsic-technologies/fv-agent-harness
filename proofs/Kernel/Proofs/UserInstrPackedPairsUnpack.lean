import Kernel.Proofs.ColdGuardFillSimdPacked
import Kernel.Proofs.FxStateUserInstrInfo

namespace Kernel.Proofs.Direct.UserInstr.Packed
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
open Fx (Action Sets Uniform)
open FxMove (Selected)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false
set_option backward.isDefEq.lazyWhnfCore false

structure Unpack where
  wide : Nat
  width : UserAccess.Width wide
  reg : Operation 64
  mem : BitVec 64 → BitVec wide → Except (Runtime.Error Empty) (BitVec 64)
  xx : Operation 128
  reg_ok : ∀ a b, ∃ r, reg a b = .ok r
  mem_ok : ∀ a b, ∃ r, mem a b = .ok r
  xx_ok : ∀ a b, ∃ r, xx a b = .ok r

def Unpack.binary (u : Unpack) : Binary := ⟨u.reg,u.xx,u.reg_ok,u.xx_ok⟩

variable [inst : Bindings]

def unpackCheck (c : Instruction_Context) (cont : Action Unit) : Action Unit := do
  if not (c.rep_prefix == 0) then liftM Report_Invalid_Opcode
  if c.lock_prefix_present then liftM Report_Invalid_Opcode
  if c.osz_prefix_present then liftM Report_Invalid_Opcode
  if c.rep_prefix != 0 then liftM Report_Invalid_Opcode
  if (← CR0.EM) == 0b1 then liftM Report_Invalid_Opcode
  if (not (← CPUID_MMX)) then liftM Report_Invalid_Opcode
  if (← CR0.TS) == 0b1 then liftM Report_Not_Available_Exception
  FP87.Check_For_Pending_Unmasked_Floating_Point_Exceptions
  cont

def unpackFinish (ip : Addr) (reg : BitVec 3) (r : Except (Runtime.Error Empty) (BitVec 64)) :
    Action Unit := do
  FP87_Status.setTOP 0b000
  modify ({ · with Next_IP := ip })
  let result ← r
  Write_MMX reg result
  FP87_Tag_Word.assign (← Std.Bits.Zero 16)

def Unpack.mmReg (u : Unpack) (ip : Addr) (c : Instruction_Context)
    (reg rm : BitVec 3) : Action Unit := do
  let a := Runtime.BitSlice.get (← Read_MMX reg) 0 64
  let b := Runtime.BitSlice.get (← Read_MMX rm) 0 64
  unpackCheck c (unpackFinish ip reg (u.reg a b))

def Unpack.mmMem (u : Unpack) (ip : Addr) (c : Instruction_Context)
    (md : BitVec 2) (reg rm : BitVec 3) : Action Unit := do
  let (off,seg,next,rip,_) ← Effective_Address c.address_size c md rm 1 ip
  let a := Runtime.BitSlice.get (← Read_MMX reg) 0 64
  let addr ← Handle_RIP_Relative_Address c.address_size rip off next
  unpackCheck c do
    let b ← Logical_Mem_Read seg addr u.wide Memory_Access_Type.Memory_Read
      Memory_Alignment_Type.Normal_Alignment false
    unpackFinish next reg (u.mem a b)

def Unpack.select (u : Unpack) (ip : Addr) (c : Instruction_Context)
    (b : BitVec 8) : Action Unit := do
  let md := b[7:6]
  let reg := b[5:3]
  let rm := b[2:0]
  let choice ← selector false c (← In_64Bit_Mode) (← CPUID_MMX) (← CPUID_SSE2) b
  if choice == 1 then
    u.mmMem (← Std.Bits.Add_int (n := 64) ip 2) c md reg rm
    return ()
  if choice == -1 then
    Unimplemented_Feature (missing false) false true
    return ()
  if choice == 2 then
    u.mmReg (← Std.Bits.Add_int (n := 64) ip 2) c reg rm
    return ()
  if choice == -2 then
    Unimplemented_Feature (missing false) false true
    return ()
  if choice == 3 then
    u.binary.xxMem (← Std.Bits.Add_int (n := 64) ip 2) c md reg rm
    return ()
  if choice == -3 then
    Unimplemented_Feature "disabled decoder capability: CPUID_SSE2" false true
    return ()
  if choice == 4 then
    u.binary.xxReg (← Std.Bits.Add_int (n := 64) ip 2) c md reg rm
    return ()
  if choice == -4 then
    Unimplemented_Feature "disabled decoder capability: CPUID_SSE2" false true
    return ()
  Unimplemented_Feature "unselected instruction form" false true

def Unpack.decode (u : Unpack) : Addr → Instruction_Context → Action Unit :=
  getMod u.select

def Unpack.action (u : Unpack) (mm : Bool) (ip : Addr) (c : Instruction_Context)
    (b : BitVec 8) : Action Unit :=
  let md := b.extractLsb' 6 2
  let reg := b.extractLsb' 3 3
  let rm := b.extractLsb' 0 3
  let next := BitVec.add ip 2#64
  if c.osz_prefix_present then
    if md = 3 then u.binary.xxReg next c md reg rm else u.binary.xxMem next c md reg rm
  else if mm then
    if md = 3 then u.mmReg next c reg rm else u.mmMem next c md reg rm
  else Unimplemented_Feature (missing false) false true

theorem Uniform.mmx (env : Walk.PlatformControls inst) : Uniform CPUID_MMX := by
  intro s _
  obtain ⟨v,report⟩ := env.features s CPUID_MMX_Encoding
  refine ⟨_,_,.done v (.refl s),?_⟩
  intro z
  unfold CPUID_MMX
  exact readCPUIDFeature_run (reportsCPUFeature_of_sameControls
    (s := s) (t := Fx.overlay s z) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ report)

variable {ip : Addr} {m : Action Unit}

theorem unpackCheck_sets (env : Walk.PlatformControls inst) (c : Instruction_Context)
    (h : Sets ip m) : Sets ip (unpackCheck c m) := by
  have em : Uniform CR0.EM :=
    Uniform.read (v := fun s => Runtime.BitSlice.get s.CR0 2 1) (fun _ => rfl) (fun _ _ => rfl)
  have ts : Uniform CR0.TS :=
    Uniform.read (v := fun s => Runtime.BitSlice.get s.CR0 3 1) (fun _ => rfl) (fun _ _ => rfl)
  unfold unpackCheck
  iterate 4 apply reject
  refine em.thenSets (fun _ => ?_)
  apply reject
  refine (Uniform.mmx env).thenSets (fun _ => ?_)
  apply reject
  refine ts.thenSets (fun _ => ?_)
  apply unavailable
  exact Uniform.checkPending.thenSets (fun _ => h)

omit inst in
theorem unpackFinish_sets (ip : Addr) (reg : BitVec 3) {r : Except (Runtime.Error Empty) (BitVec 64)}
    {v : BitVec 64} (total : r = .ok v) : Sets ip (unpackFinish ip reg r) := by
  unfold unpackFinish
  apply Sets.setTOP
  refine (Sets.next ip).thenUniform (fun _ => ?_)
  refine (Uniform.lift total).bind (fun v => ?_)
  exact (Uniform.writeMMX reg v).bind (fun _ => Uniform.tagZero)

theorem Unpack.mmReg_sets (u : Unpack) (env : Walk.PlatformControls inst) (ip : Addr)
    (c : Instruction_Context) (reg rm : BitVec 3) : Sets ip (u.mmReg ip c reg rm) := by
  unfold Unpack.mmReg
  refine (Uniform.readMMX reg).thenSets (fun a => ?_)
  refine (Uniform.readMMX rm).thenSets (fun b => ?_)
  apply unpackCheck_sets env
  obtain ⟨_,total⟩ := u.reg_ok (Runtime.BitSlice.get a 0 64) (Runtime.BitSlice.get b 0 64)
  exact unpackFinish_sets ip reg total

variable {i : Fin 16} {s : BusCpu} {c : Instruction_Context} {x : BitVec 8} {n j k : Nat}
  {keep : Bool}

theorem Selected.cr0mmx {op : Opcode i s true c ip x n j keep} (d : DecoderState inst i s)
    {act : Action Unit} (cont : Selected op k act) :
    Selected op k (do
      if ((← CR0.EM) == 1#1) then liftM Report_Invalid_Opcode
      if (not (← CPUID_MMX)) then liftM Report_Invalid_Opcode
      if ((← CR0.TS) == 1#1) then liftM Report_Not_Available_Exception
      act) := by
  have ok (z : BusCpu) (v : Prefix.Variant i s z) :
      Prelude.CR0.SSEEnabled (afterFetches z k).CR0 := by
    obtain ⟨_,_,_,_,rfl⟩ := v
    change Prelude.CR0.SSEEnabled s.CR0
    rw [d.hardware.machine.cr0]
    exact ⟨rfl,rfl⟩
  obtain ⟨_,_,f,feat⟩ := FxMove.features d k
  intro decode
  cases f with
  | true =>
    apply cont
    intro z v
    rw [decode z v]
    apply congrArg some
    spec_bind_with (cr0EM_run_of_cr0 (ok z v))
    spec_bind_with (feat z v).2.2
    spec_bind_with (cr0TS_run_of_cr0 (ok z v))
    rfl
  | false =>
    refine FxMove.reg (k := k) op d (Fx.Sets.invalid _) ?_
    intro z v
    rw [decode z v]
    apply congrArg some
    spec_bind_with (cr0EM_run_of_cr0 (ok z v))
    spec_bind_with (feat z v).2.2
    rfl

theorem Unpack.mmRead (u : Unpack) (op : Opcode i s true c ip x n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (md : BitVec 2) (reg rm : BitVec 3) (hm : md ≠ 3) :
    Selected op k (u.mmMem (BitVec.add ip 2#64) c md reg rm) := by
  unfold Unpack.mmMem
  refine FxMove.Selected.address d hm (fun _ _ next _ _ l canon which => ?_)
  refine FxMove.Selected.mmx reg (fun a => ?_)
  refine FxMove.Selected.relative d extra which (fun _ _ hs => ?_)
  unfold unpackCheck
  iterate 4 apply FxMove.Selected.branch d
  apply Selected.cr0mmx d
  apply FxMove.Selected.checkPending d
  intro sel
  exact Fx.Selected.read (op := op) (k := l) (N := u.wide) sel d hs u.width canon
    (fun b => unpackFinish_sets next reg (u.mem_ok (Runtime.BitSlice.get a 0 64) b).choose_spec)

theorem Unpack.select_run (u : Unpack) (mm : Bool) (ip : Addr) (c : Instruction_Context)
    (b : BitVec 8) (mode : In64BitMode s)
    (hm : Prelude.ReportsCPUFeature inst.processor s CPUID_MMX_Encoding mm)
    (hs : Prelude.ReportsCPUFeature inst.processor s CPUID_SSE2_Encoding true) :
    (u.select ip c b).run s = (u.action mm ip c b).run s := by
  have h1 : CPUID_MMX.run s = (.ok mm,s) := readCPUIDFeature_run hm
  have h2 : CPUID_SSE2.run s = (.ok true,s) := readCPUIDFeature_run hs
  unfold Unpack.select
  spec_bind_with mode
  spec_bind_with h1
  spec_bind_with h2
  rw [select_index]
  unfold Unpack.action
  cases osz : c.osz_prefix_present
  · cases mm
    · by_cases h : b.extractLsb' 6 2 = 3
      all_goals
        simp only [h,Bool.false_eq_true,↓reduceIte]
        spec_bind_rfl
        exact specM_bind_pure_unit_run _ _
    · by_cases h : b.extractLsb' 6 2 = 3
      all_goals
        simp only [h,Bool.false_eq_true,↓reduceIte]
        spec_bind_rfl
        spec_bind_rfl
        exact specM_bind_pure_unit_run _ _
  · by_cases h : b.extractLsb' 6 2 = 3
    all_goals
      simp only [sliceInclusive_eq,bitSlice_get_bitVec,Int.reduceToNat,Int.reduceSub,Int.reduceAdd,
        h,↓reduceIte]
      spec_bind_rfl
      spec_bind_rfl
      exact specM_bind_pure_unit_run _ _

theorem Unpack.selected (u : Unpack) (dispatch : Dispatch x u.decode)
    (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s) :
    PathReplay i s ∨ ∃ b k mm, SelectedRun i s ip c n k (u.action mm ip c b) := by
  rcases Dispatch.fetch u.select dispatch op d with done | ⟨b,k,run⟩
  · exact .inl done
  obtain ⟨mm,report⟩ := Fx.mmx d k
  refine .inr ⟨b,k,mm,?_⟩
  intro z v
  rw [run z v,u.select_run mm ip c b (d.mode.after v k) (report z v)
    (Fx.sse2 d.hardware.machine.env _)]

theorem Unpack.replay (u : Unpack) (dispatch : Dispatch x u.decode)
    (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) : PathReplay i s := by
  rcases u.selected dispatch op d with done | ⟨b,k,mm,run⟩
  · exact done
  have next : Canonical (BitVec.add ip 2#64) := Canonical.next (op.low d) (k := 2) (by decide)
  unfold Unpack.action at run
  dsimp only at run
  split at run
  · split at run
    · rename_i h
      rw [h] at run
      exact (u.binary.xxReg_sets op.legacy _ _ _).replay op d next k run
    · rename_i h
      exact u.binary.xxRead op d extra _ _ _ h run
  · split at run
    · split at run
      · exact (u.mmReg_sets d.hardware.machine.env _ c _ _).replay op d next k run
      · rename_i h
        exact u.mmRead op d extra _ _ _ h run
    · exact disabled false op run

end Kernel.Proofs.Direct.UserInstr.Packed
