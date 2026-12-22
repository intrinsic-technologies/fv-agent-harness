import Kernel.Proofs.PrepMsrUserInstrBitOps
import Kernel.Proofs.UserInstrMemory

namespace Kernel.Proofs.Direct.UserInstr.BitForm
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

variable {w : Int} {i : Fin 16} {s z : BusCpu} {n j : Nat} {ip : Addr}
  {c : Instruction_Context} {keep : Bool} {byte : BitVec 8}

def regTail (kind : Option Edit) (r : BitVec 5) (w : Int) (x y : Runtime.Bits w) :
    Prefix.SM Unit :=
  match kind with
  | none => Instructions.Operations.BT w x y
  | some e => do Write_GPR (size := w) r (← e.run w x y)

def atNext (s : BusCpu) (k : Nat) (a : Addr) : BusCpu :=
  {afterFetches s k with Next_IP := a}

def atLoad (s : BusCpu) (k : Nat) (a : Addr) : BusCpu :=
  {dataAccess (afterFetches s k) "load" with Next_IP := a}

theorem nextVariant (v : Prefix.Variant i s z) (k : Nat) (a : Addr) :
    Prefix.Variant i (atNext s k a) (atNext z k a) :=
  variantNext (variantAfter v k) a

theorem loadVariant (v : Prefix.Variant i s z) (k : Nat) (a : Addr) :
    Prefix.Variant i (atLoad s k a) (atLoad z k a) :=
  variantNext (variantLoad (variantAfter v k)) a

variable [inst : Bindings]

theorem regResult (op : Opcode i s true c ip byte n j keep) (d : DecoderState inst i s)
    (k : Nat) (a : Addr) (can : Canonical a) (kind : Option Edit)
    (r : BitVec 5) (size : Size w) (x y : Runtime.Bits w)
    (run : ∀ z, Prefix.Variant i s z → (decoder true ip c).run (afterFetches z n) =
      some ((regTail kind r w x y).run (atNext z k a))) : PathReplay i s := by
  cases kind with
  | none =>
    obtain ⟨⟨⟩,o,f,out⟩ := test size x y i (atNext s k a)
    refine (op.memory d (Regs.linear s a (f.store s.RFLAGS)) (.status _ _) ⟨o,[],[]⟩
      (by intro p hp; cases hp) (.straight rfl can) ?_).path
    intro z v
    rw [run z v,regTail,out _ (nextVariant v k a)]
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  | some e =>
    obtain ⟨value,o,f,out⟩ := e.computes size x y i (atNext s k a)
    let u := {Regs.linear s a (f.store s.RFLAGS) with
      regs := Vector.set s.GPR (gprIndex r) (mergeGPR w.toNat value s.GPR[gprIndex r])}
    refine (op.memory d u (.status s.RFLAGS f) ⟨o,[],[]⟩
      (by intro p hp; cases hp) (.straight rfl can) ?_).path
    intro z v
    have mode : In64BitMode (updated (atNext z k a) o f) :=
      (d.mode.after v k).of_cs_lma_eq rfl rfl
    rw [run z v,regTail,specM_bind_run _ _ (out _ (nextVariant v k a)),
      writeGPR_run _ r w (.inr size) _ mode]
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl

def memTail (kind : Option Edit) (seg : Segment) (off : Addr) (lock : Bool)
    (w : Int) (x y : Runtime.Bits w) : Prefix.SM Unit :=
  match kind with
  | none => Instructions.Operations.BT w x y
  | some e => do
    let val ← e.run w x y
    Logical_Mem_Write (size := w) seg off val .Normal_Alignment lock false
      .Memory_Type_Unknown false

variable {seg : Segment} {off addr : Addr}

theorem store (h : AccessState inst i s) (hs : SegmentOK seg off addr) (size : Size w)
    (value : Runtime.Bits w) (lock : Bool) :
    (∃ e, DataFault e ∧ ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Write (size := w) seg off value .Normal_Alignment lock false
        .Memory_Type_Unknown false).run z = (.error e,afterFetches z 1)) ∨
    (∃ ops, Confined i ops ∧ ∀ z, Prefix.Variant i s z →
      (Logical_Mem_Write (size := w) seg off value .Normal_Alignment lock false
        .Memory_Type_Unknown false).run z = (.ok (),afterStore z ops)) := by
  have width := size.width
  rcases size with rfl|rfl|rfl <;>
    exact UserAccess.write h.hardware h.holes h.backed hs width value
      .Normal_Alignment lock false .Memory_Type_Unknown false

theorem memResult (op : Opcode i s true c ip byte n j keep) (d : DecoderState inst i s)
    (k : Nat) (a : Addr) (can : Canonical a) (kind : Option Edit)
    (hs : SegmentOK seg off addr) (lock : Bool) (size : Size w) (x y : Runtime.Bits w)
    (run : ∀ z, Prefix.Variant i s z → (decoder true ip c).run (afterFetches z n) =
      some ((memTail kind seg off lock w x y).run (atLoad z k a))) : PathReplay i s := by
  cases kind with
  | none =>
    obtain ⟨⟨⟩,o,f,out⟩ := test size x y i (atLoad s k a)
    refine (op.memory d (Regs.linear s a (f.store s.RFLAGS)) (.status _ _) ⟨o,["load"],[]⟩
      (by intro p hp; cases hp) (.straight rfl can) ?_).path
    intro z v
    rw [run z v,memTail,out _ (loadVariant v k a)]
    obtain ⟨_,_,_,_,rfl⟩ := v
    rfl
  | some e =>
    obtain ⟨value,o,f,out⟩ := e.computes size x y i (atLoad s k a)
    let u := Regs.linear s a (f.store s.RFLAGS)
    have base : AccessState inst i s := ⟨d.hardware,d.memory.holes,d.memory.slots i⟩
    have load : AccessState inst i (atLoad s k a) := ((base.after k).load).next a
    let t := updated (atLoad s k a) o f
    rcases store (accessUpdated load o f) hs size value lock with
        ⟨err,herr,fail⟩|⟨ops,hc,ok⟩
    · let eff : MemEffect := ⟨(afterFetches t 1).oracle,["load"],[]⟩
      refine (op.memoryFault d u (.status s.RFLAGS f) eff (by intro p hp; cases hp) herr ?_).path
      intro z v
      have v' := loadVariant v k a
      rw [run z v,memTail,specM_bind_run _ _ (out _ v'),fail _ (variantUpdated v' o f)]
      obtain ⟨_,_,_,_,rfl⟩ := v
      rfl
    · let eff : MemEffect := ⟨(afterStore t ops).oracle,["store","load"],ops⟩
      refine (op.memory d u (.status s.RFLAGS f) eff hc (.straight rfl can) ?_).path
      intro z v
      have v' := loadVariant v k a
      rw [run z v,memTail,specM_bind_run _ _ (out _ v'),ok _ (variantUpdated v' o f)]
      obtain ⟨_,_,_,_,rfl⟩ := v
      rfl

end Kernel.Proofs.Direct.UserInstr.BitForm
