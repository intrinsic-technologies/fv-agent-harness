import Kernel.Proofs.UserAccessChain
import X86Proofs.Instructions.Btc.Operation
import X86Proofs.Instructions.Btr.Operation
import X86Proofs.Instructions.Bts.Operation
import X86Proofs.Instructions.Shld.Operation
import X86Proofs.Instructions.Shrd.Operation
import Kernel.Proofs.UserInstrBytes

namespace Kernel.Proofs.Direct.UserInstr.BitForm
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec UserAccess
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

def Size (w : Int) : Prop := w = 16 ∨ w = 32 ∨ w = 64

variable {w : Int} {s z : BusCpu} {i : Fin 16}

theorem Size.nat (h : Size w) : w.toNat = 16 ∨ w.toNat = 32 ∨ w.toNat = 64 := by
  unfold Size at h
  omega

theorem Size.width (h : Size w) : Width w.toNat := by
  have := h.nat
  unfold Width
  omega

theorem Size.offset (h : Size w) (y : Runtime.Bits w) :
    Calculate_Bit_Offset (operand_size := w) y = .ok (bitStringOffset y) := by
  rcases h with rfl|rfl|rfl
  · exact calculateBitOffset_eq 16 (by decide) y
  · exact calculateBitOffset_eq 32 (by decide) y
  · exact calculateBitOffset_eq 64 (by decide) y

def updated (t : BusCpu) (o : Runtime.Oracle) (f : StatusFlags) : BusCpu :=
  setFlags {t with oracle := o} f

theorem variantUpdated (v : Prefix.Variant i s z) (o : Runtime.Oracle) (f : StatusFlags) :
    Prefix.Variant i (updated s o f) (updated z o f) :=
  variantMap v (fun t => updated t o f) rfl (fun _ _ _ => rfl)

theorem accessUpdated [inst : Bindings] (h : AccessState inst i s)
    (o : Runtime.Oracle) (f : StatusFlags) : AccessState inst i (updated s o f) := by
  refine h.transfer ?_ rfl
  simp only [fixedPart,updated,setFlags,beforeFetch,resetStepFields,clearStatusFlags_store]

def Computes {α : Type} (a : Prefix.SM α) : Prop :=
  ∀ (i : Fin 16) (s : BusCpu), ∃ x o f, ∀ z, Prefix.Variant i s z →
    a.run z = (.ok x,updated z o f)

theorem test (h : Size w) (x y : Runtime.Bits w) :
    Computes (Instructions.Operations.BT w x y) := by
  intro i t
  refine ⟨(),oracleSkip t.oracle 4,
    btSpec (fun k => oracleBit (oracleSkip t.oracle k)) (StatusFlags.ofRFLAGS t.RFLAGS) x y,?_⟩
  intro z v
  obtain ⟨_,_,_,_,rfl⟩ := v
  rcases h with rfl|rfl|rfl
  · exact bt_operation _ 16 (by decide) x y
  · exact bt_operation _ 32 (by decide) x y
  · exact bt_operation _ 64 (by decide) x y

inductive Edit where
  | set
  | reset
  | flip
  | left (count : BitVec 8)
  | right (count : BitVec 8)

def Edit.run (kind : Edit) (w : Int) (x y : Runtime.Bits w) : Prefix.SM (Runtime.Bits w) :=
  match kind with
  | .set => Instructions.Operations.BTS w x y
  | .reset => Instructions.Operations.BTR w x y
  | .flip => Instructions.Operations.BTC w x y
  | .left count => Instructions.Operations.SHLD w x y count
  | .right count => Instructions.Operations.SHRD w x y count

private theorem computeNat (kind : Edit) {n : Nat} (h : n = 16 ∨ n = 32 ∨ n = 64)
    (x y : BitVec n) : Computes (kind.run n x y) := by
  intro i t
  let bit := fun k => oracleBit (oracleSkip t.oracle k)
  let flags := StatusFlags.ofRFLAGS t.RFLAGS
  cases kind with
  | set =>
    let r := btsSpec bit flags x y
    refine ⟨r.1,oracleSkip t.oracle 4,r.2,?_⟩
    intro z v
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact bts_operation _ n h x y
  | reset =>
    let r := btrSpec bit flags x y
    refine ⟨r.1,oracleSkip t.oracle 4,r.2,?_⟩
    intro z v
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact btr_operation _ n h x y
  | flip =>
    let r := btcSpec bit flags x y
    refine ⟨r.1,oracleSkip t.oracle 4,r.2,?_⟩
    intro z v
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact btc_operation _ n h x y
  | left count =>
    let c := shiftCount n count
    let r := shldSpec bit (t.oracle.take n).1 flags c x y
    refine ⟨r.1,oracleSkip t.oracle (shldOracleBits n c),r.2,?_⟩
    intro z v
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact shld_operation _ n h x y count
  | right count =>
    let c := shiftCount n count
    let r := shrdSpec bit (t.oracle.take n).1 flags c x y
    refine ⟨r.1,oracleSkip t.oracle (shrdOracleBits n c),r.2,?_⟩
    intro z v
    obtain ⟨_,_,_,_,rfl⟩ := v
    exact shrd_operation _ n h x y count

theorem Edit.computes (kind : Edit) (h : Size w) (x y : Runtime.Bits w) :
    Computes (kind.run w x y) := by
  rcases h with rfl|rfl|rfl
  · exact computeNat kind (n := 16) (by decide) x y
  · exact computeNat kind (n := 32) (by decide) x y
  · exact computeNat kind (n := 64) (by decide) x y

end Kernel.Proofs.Direct.UserInstr.BitForm
