import Kernel.Proofs.UserRunAluOp
import Kernel.Proofs.UserInstrMemory

namespace Kernel.Proofs.Direct.UserInstr.AluSource
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open AluImm (Kind)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {ip : Addr} {c : Instruction_Context}
  {x : BitVec 8} {n j w : Nat} {keep : Bool} {f : Registers}

omit inst in
private theorem commitWrite (dst : Operand w) (reg : ∃ idx, dst = .reg idx ∨ dst = .regHigh idx)
    (val : BitVec w × StatusFlags) (bits : Nat) (a : Addr) (o : Runtime.Oracle)
    (events : List String) (z : BusCpu) :
    applyResult dst (.write val bits) {(MemEffect.mk o events []).apply z with Next_IP := a} =
      ({Regs.linear z a (val.2.store z.RFLAGS) with regs := gprWrite dst z.GPR val.1} : Regs).apply
        ((MemEffect.mk (oracleSkip o bits) events []).apply z) := by
  obtain ⟨idx,rfl | rfl⟩ := reg <;> rfl

private theorem result (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (dst : Operand w) (reg : ∃ idx, dst = .reg idx ∨ dst = .regHigh idx)
    (out : AluImm.Result w) (a : Addr) (can : Canonical a) (o : Runtime.Oracle) (events : List String)
    (run : ∀ z, Prefix.Variant i s z → (decoder false ip c).run (afterFetches z n) =
      some (.ok (),applyResult dst out {(MemEffect.mk o events []).apply z with Next_IP := a})) :
    PathReplay i s := by
  have confined : UserAccess.Confined i [] := by
    intro _ hit
    contradiction
  cases out with
  | write val bits =>
    let e := MemEffect.mk (oracleSkip o bits) events []
    let regs := {Regs.linear s a (val.2.store s.RFLAGS) with regs := gprWrite dst s.GPR val.1}
    refine (op.memory d regs (.status _ val.2) e confined (.straight rfl can) ?_).path
    intro z v
    rw [run z v, commitWrite dst reg]
    have heq : Regs.linear z a (val.2.store z.RFLAGS) = Regs.linear s a (val.2.store s.RFLAGS) ∧
        z.GPR = s.GPR := by
      obtain ⟨_,_,_,_,rfl⟩ := v
      exact ⟨rfl,rfl⟩
    rw [heq.1,heq.2]
  | flags val bits =>
    let e := MemEffect.mk (oracleSkip o bits) events []
    refine (op.memory d (Regs.linear s a (val.store s.RFLAGS)) (.status _ val) e confined
      (.straight rfl can) ?_).path
    intro z v
    rw [run z v]
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl

def finish (f : Registers) (kind : Kind) (rev : Bool) (r : BitVec 5)
    (u v : BitVec f.size.toNat) : Prefix.SM Unit :=
  execute kind f.size (f.write r) (if rev then v else u) (if rev then u else v)

theorem completed (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (h : Valid f) (kind : Kind) (rev : Bool) (r : BitVec 5) (u v : BitVec f.size.toNat)
    (a : Addr) (can : Canonical a) (o : Runtime.Oracle) (events : List String)
    (run : ∀ z, Prefix.Variant i s z → (decoder false ip c).run (afterFetches z n) =
      some ((finish f kind rev r u v).run
        {(MemEffect.mk o events []).apply z with Next_IP := a})) : PathReplay i s := by
  let out := kind.eval (if rev then v else u) (if rev then u else v)
    (StatusFlags.ofRFLAGS s.RFLAGS).CF (oracleBit o)
  refine result op d (f.operand r) (h.reg r) out a can o events ?_
  intro z hz
  have m : In64BitMode {(MemEffect.mk o events []).apply z with Next_IP := a} :=
    (d.mode.after hz j).of_cs_lma_eq rfl rfl
  rw [run z hz,finish,executeRun kind f.size h.width (f.operand r) (f.write r)
    (fun t v => h.write t r v) _ _ _ m]
  obtain ⟨_,_,_,_,rfl⟩ := hz
  rfl

def load (f : Registers) (kind : Kind) (rev : Bool) (r : BitVec 5) (u : BitVec f.size.toNat)
    (seg : Segment) (off a : Addr) : Prefix.SM Unit := do
  let v ← Logical_Mem_Read seg off f.size .Memory_Read .Normal_Alignment false
  modify ({ · with Next_IP := a })
  finish f kind rev r u v

private theorem read (h : UserAccess.AccessState inst i s)
    {seg : Segment} {off addr : Addr} (hs : UserAccess.SegmentOK seg off addr)
    (size : Int) (width : Width size) :
    (∃ err, UserAccess.DataFault err ∧ ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Read seg off size .Memory_Read .Normal_Alignment false).run z =
        (.error err,afterFetches z 1)) ∨
    (∃ v : BitVec size.toNat, ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Read seg off size .Memory_Read .Normal_Alignment false).run z =
        (.ok v,dataAccess z "load")) := by
  unfold Width at width
  obtain ⟨k,rfl⟩ : ∃ k : Nat, size = k := ⟨size.toNat,by omega⟩
  have hw : UserAccess.Width k := by unfold UserAccess.Width; omega
  exact UserAccess.read h.hardware h.holes h.backed hs hw .Normal_Alignment
    .Memory_Read (.inl rfl) false (by simp) (by simp)

theorem memory (op : Opcode i s false c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (h : Valid f) (kind : Kind) (rev : Bool) (r : BitVec 5)
    (u : BitVec f.size.toNat) (seg : Segment) (which : seg = effSegment c s.DS ∨ seg = effSegment c s.SS)
    (off a : Addr) (can : Canonical a) (k : Nat)
    (run : op.RunsForm k (load f kind rev r u seg off a)) : PathReplay i s := by
  obtain ⟨_,hs⟩ := extra.segment d op.legacy which off
  have access : UserAccess.AccessState inst i s := ⟨d.hardware,d.memory.holes,d.memory.slots i⟩
  rcases read (access.after k) hs _ h.width with ⟨err,fault,bad⟩ | ⟨v,good⟩
  · let regs := Regs.linear s s.Next_IP s.RFLAGS
    let e := MemEffect.mk (afterFetches (afterFetches s k) 1).oracle [] []
    have hc : UserAccess.Confined i e.stores := by
      intro _ hit
      contradiction
    refine (op.memoryFault d regs (.refl _) e hc fault ?_).path
    intro z hz
    rw [run z hz]
    apply congrArg some
    unfold load
    refine (specM_bind_run_error _ _ (bad _ (UserAccess.variantAfter hz k))).trans ?_
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  · refine completed op d h kind rev r u v a can (dataAccess (afterFetches s k) "load").oracle
      ["load"] ?_
    intro z hz
    rw [run z hz]
    apply congrArg some
    unfold load
    spec_bind_with (good _ (UserAccess.variantAfter hz k))
    spec_bind_rfl
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl

end Kernel.Proofs.Direct.UserInstr.AluSource
