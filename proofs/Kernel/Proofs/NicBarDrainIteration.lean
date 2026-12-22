import Kernel.Proofs.NicBarDrainFrame

namespace Kernel.Proofs.Direct.NicBar.Drain
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Statement
open EntryRestore.Nic.Link (counter increment accepted)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def changed (op : UInt8) := [2,6,7,8,9,(counter op).val]

def Action (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (start : Nat) (more stop : Addr) (op : UInt8) (h : Nat) (up : Bool)
    (j : Nat) (y : PlatformState) : Prop :=
  (y.cpu.RIP = stop ∧ (y.cpu.GPR[2] = 1 ∨ y.cpu.GPR[2] = 2) ∧
    y.cpu.GPR[counter op].toNat = h ∧ Saved e sig b start h up j y) ∨
  (y.cpu.RIP = more ∧ y.cpu.GPR[counter op].toNat = h+1 ∧
    ∃ level, Saved e sig b start (h+1) level j y)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {start i j h : Nat} {op : UInt8} {up : Bool}
  {p pc test more stop : Addr}

private theorem consumedRegs (r : Regs) (which : op = 0xc3 ∨ op = 0xc0)
    (count : r[counter op].toNat = h) (fits : h+1 < 2^32) :
    KeepsRegs (changed op) r (accepted op r) ∧ (accepted op r)[counter op].toNat = h+1 := by
  constructor
  · intro t ht ne
    simp [changed] at ne
    simp (disch := omega) only [accepted,increment,Vector.getElem_set_ne]
  have ne : (counter op).val ≠ 2 ∧ (counter op).val ≠ 6 := by
    rcases which with rfl|rfl <;> decide
  change (accepted op r)[(counter op).val].toNat = _
  rw [accepted,Vector.getElem_set_ne _ _ (Ne.symm ne.2),
    Vector.getElem_set_ne _ _ (Ne.symm ne.1),increment,Vector.getElem_set_self]
  rw [BitVec.toNat_setWidth,BitVec.toNat_add,BitVec.toNat_setWidth,count,
    show (1 : BitVec 32).toNat = 1 by rfl]
  omega

variable [Kernel.Proofs.NetworkConfig]

private theorem groupAction (which : op = 0xc3 ∨ op = 0xc0) (fits : h+1 < 2^32)
    (saved : Saved e sig b start h up i x) (count : x.cpu.GPR[counter op].toNat = h)
    (used : h < x.nic.dev.ctrl.produced)
    (out : GroupResult w e sig pc test more stop op h up i x j y) :
    KeepsRegs (changed op) x.cpu.GPR y.cpu.GPR ∧ Action e sig b start more stop op h up j y := by
  obtain ⟨k,z,part,choice,last⟩ := out.path
  have atZ := saved.quiet part
  have keep : KeepsRegs (changed op) x.cpu.GPR z.cpu.GPR :=
    choice.keep.mono (by intro n hn; simp [changed] at hn ⊢; grind)
  have off : (counter op).val ∉ [2,6,7,8] := by rcases which with rfl|rfl <;> decide
  have head : z.cpu.GPR[counter op].toNat = h :=
    (congrArg BitVec.toNat (choice.keep _ (counter op).isLt off)).trans count
  rcases last with ⟨ip,regs,tail⟩|⟨ip,regs,path⟩
  · refine ⟨by rw [regs]; exact keep,.inl ⟨ip,.inl ?_,?_,atZ.quiet tail⟩⟩
    · rw [regs,choice.dx]
    · rw [regs,head]
  obtain ⟨final,next⟩ := consumedRegs z.cpu.GPR which head fits
  refine ⟨by rw [regs]; exact keep.trans final,.inr ⟨ip,by rw [regs,next],?_⟩⟩
  rcases path with ⟨tail,other,_⟩|pass
  · have present := ((saved.state.throughQuiet part.path).1.slot used).1
    exact ⟨up,(atZ.other present other).quiet tail⟩
  · exact ⟨_,atZ.payload pass⟩

theorem action (code : Header.Sites p op) (fits : h+1 < 2^32)
    (saved : Saved e sig b start h up i x)
    (out : Header.Iteration w e sig p pc more stop op h up i x j y) :
    KeepsRegs (changed op) x.cpu.GPR y.cpu.GPR ∧ Action e sig b start more stop op h up j y := by
  obtain ⟨k,a,probe,rest⟩ := out.path
  have atA := saved.keep probe.control (word_frame probe.ready.cpu.world probe.frame)
  have keep : KeepsRegs (changed op) x.cpu.GPR a.cpu.GPR :=
    probe.keep.mono (by intro n hn; simp [changed] at hn ⊢; grind)
  rcases rest with ⟨tail,ip,regs,_⟩|⟨l,z,read,group⟩
  · refine ⟨keep.trans ?_,.inl ⟨ip,.inr ?_,?_,atA.quiet tail⟩⟩
    · intro n hn ne
      simp [changed] at ne
      simp (disch := omega) only [regs,Header.emptyRegs,Vector.getElem_set_ne]
    · simp [regs,Header.emptyRegs]
    · have ne : (counter op).val ≠ 2 ∧ (counter op).val ≠ 6 := by
        rcases code.which with rfl|rfl <;> decide
      change y.cpu.GPR[(counter op).val].toNat = _
      rw [regs,Header.emptyRegs,Vector.getElem_set_ne _ _ (Ne.symm ne.2),
        Vector.getElem_set_ne _ _ (Ne.symm ne.1)]
      exact probe.count
  have atZ := atA.keep read.control (word_frame read.ready.cpu.world read.frame)
  obtain ⟨final,res⟩ := groupAction code.which fits atZ read.input.count read.input.used group
  have middle : KeepsRegs (changed op) a.cpu.GPR z.cpu.GPR :=
    read.keep.mono (by intro n hn; simp [changed] at hn ⊢; grind)
  exact ⟨keep.trans (middle.trans final),res⟩

end Kernel.Proofs.Direct.NicBar.Drain
