import Kernel.Proofs.DwordCompareWriteReady
import Kernel.Proofs.DwordCompareWriteSeek
import Kernel.Proofs.KernelTables.DispatchContract
import X86Proofs.Refine.Lemma.Norm

namespace Kernel.Proofs.Direct.SlotModel.SysSeek
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (FdTables slotNumber)
open Kernel.Proofs.Direct.FsRun (TableBytes Balanced)
open DwordCompare.Write (slotWord slotValue ebadf sizeNow position activeFile)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 320000

structure Decision where
  steps : Nat
  result : Addr
  write : Option (Fin 128)

def invalid : Addr := 0xffffffffffffffea
def unseekable : Addr := 0xffffffffffffffe3
def limit : Addr := 0x7fffffffffffffff

theorem positive (af : Bool) (v : Addr) :
    condHolds 15 (testSpec af v v) = decide (0 < v.toInt) := by
  change (!((v &&& v == 0) || ((v &&& v).msb != false))) = _
  rw [BitVec.and_self,BitVec.msb_eq_toInt,Bool.eq_iff_iff]
  simp only [Bool.not_eq_true',Bool.or_eq_false_iff,beq_eq_false_iff_ne,
    decide_eq_true_eq,decide_eq_false_iff_not,Bool.bne_false]
  simp only [ne_eq,← BitVec.toInt_inj]
  change (¬ v.toInt = 0) ∧ (¬ v.toInt < 0) ↔ 0 < v.toInt
  omega

theorem greater (a b : Addr) :
    condHolds 15 (cmpSpec a b) = decide (b.toInt < a.toInt) := by
  rw [condHolds_15,cmpSpec_ZF,cmpSpec_lt,beq_or_toInt_lt,Bool.eq_iff_iff]
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
  omega

def overflow (base delta : Addr) :=
  0 < delta.toInt ∧ (limit ^^^ delta).toInt < base.toInt

instance (base delta : Addr) : Decidable (overflow base delta) := by
  unfold overflow
  infer_instance

theorem overflow_test (af : Bool) (base delta : Addr) :
    (condHolds 15 (testSpec af delta delta) &&
      condHolds 15 (cmpSpec base (limit ^^^ delta))) = decide (overflow base delta) := by
  rw [positive,greater,Bool.eq_iff_iff]
  simp only [Bool.and_eq_true,decide_eq_true_eq,overflow]

theorem negative (base delta : Addr) :
    condHolds 8 (addSpec base delta).2 = decide ((base+delta).toInt < 0) := by
  change (base+delta).msb = _
  rw [BitVec.msb_eq_toInt]

def arithmetic (k : Fin 128) (n : Nat) (base delta : Addr) : Decision :=
  if overflow base delta then ⟨n+10,invalid,none⟩
  else if (base+delta).toInt < 0 then ⟨n+12,invalid,none⟩
  else ⟨n+14,base+delta,some k⟩

def regular (m : Ram) (k : Fin 128) (delta whence : Addr) : Decision :=
  if whence = 0 then arithmetic k 22 0 delta
  else if whence = 2 then arithmetic k 28 (sizeNow m k) delta
  else if whence = 1 then arithmetic k 29 (position m k) delta
  else ⟨28,invalid,none⟩

def classify (m : Ram) (k : Fin 128) (delta whence : Addr) : Decision :=
  if ofKind m k.val = 1 then regular m k delta whence
  else if ofKind m k.val = 2 then
    if whence ||| delta = 0 then ⟨31,0,some k⟩ else ⟨27,invalid,none⟩
  else ⟨24,unseekable,none⟩

def resolve (m : Ram) (v : BitVec 16) (delta whence : Addr) : Decision :=
  if h : 0 < v.toNat ∧ v.toNat ≤ 128 then
    classify m ⟨v.toNat - 1,by omega⟩ delta whence
  else ⟨11,ebadf,none⟩

def choose (m : Ram) (i : Fin 16) (fd delta whence : Addr) : Decision :=
  if h : fd.toNat < 32 then resolve m (slotWord m i ⟨fd.toNat,h⟩) delta whence
  else ⟨7,ebadf,none⟩

def ReadByte (p : Addr) := TableBytes p ∨ (0x211d60 ≤ p.toNat ∧ p.toNat < 0x212960)

variable {m r : Ram} {i : Fin 16} {d : Fin 32} {k : Fin 128}
  {fd delta whence : Addr} {p : Addr}

theorem ReadByte.input (hp : ReadByte p) : Inputs p := by
  rcases hp with h|h
  · exact h.records.input
  · exact Direct.FsRun.Records.input ⟨by omega,by omega⟩

theorem rowRead (fr : Frame ReadByte m r) (k : Fin 128) (off bits : Nat)
    (fit : off + bits/8 ≤ 24) :
    memLoad r (ofileAddr k.val + bump off) bits = memLoad m (ofileAddr k.val + bump off) bits := by
  have := ofileAddr_bounds k.isLt
  apply fr.load
  exact Inside.plus (by omega) (by omega) (fun _ _ _ => .inr ⟨by omega,by omega⟩)

theorem sizeRead (fr : Frame ReadByte m r) (bound : (ofObj m k.val).toNat < 256) :
    sizeNow r k = sizeNow m k := by
  have obj : ofObj r k.val = ofObj m k.val := rowRead fr k 8 32 (by decide)
  have := inodeAddr_bounds bound
  rw [sizeNow,sizeNow,obj,inoSize,inoSize]
  apply fr.load
  exact Inside.plus (k := 8) (by omega) (by omega) (fun _ _ _ => .inl (.inl (.inr ⟨by omega,by omega⟩)))

theorem regularRead (fr : Frame ReadByte m r) (bound : (ofObj m k.val).toNat < 256) :
    regular r k delta whence = regular m k delta whence := by
  have pos : position r k = position m k := rowRead fr k 16 64 (by decide)
  rw [regular,regular,sizeRead fr bound,pos]

theorem classifyRead (fr : Frame ReadByte m r) (tables : FdTables m) (bal : Balanced m)
    (slot : slotNumber m i d = k.val+1) :
    classify r k delta whence = classify m k delta whence := by
  have tag : ofKind r k.val = ofKind m k.val := rowRead fr k 4 32 (by decide)
  rw [classify,classify,tag]
  by_cases file : ofKind m k.val = 1
  · rw [ite_eq_left file,ite_eq_left file]
    exact regularRead fr (activeFile tables bal slot file).1
  rw [ite_eq_right file,ite_eq_right file]

end Kernel.Proofs.Direct.SlotModel.SysSeek
