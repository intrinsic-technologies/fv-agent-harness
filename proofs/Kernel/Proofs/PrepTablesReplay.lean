import Kernel.Proofs.PrepTables
import Kernel.Proofs.PrepJoinRestore
import Kernel.Proofs.PrepJoinEarlyMemory

namespace Kernel.Proofs.Direct.PrepTables

open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.GrubBoot
open PrepJoin
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def Op.dest : Op → Addr
  | .lgdt => 0x2001f8
  | .ltr => 0x200254
  | .lldt => 0x20025a
  | .lidt => 0x2002e6

def Op.early : Op → Bool
  | .lidt => false
  | _ => true

def Op.update (op : Op) (z : X86.State Unit) : X86.State Unit :=
  match op with
  | .lgdt => z
  | .ltr => {z with TR := DescriptorRead.ktr}
  | .lldt => {z with LDTR := mkNullSeg false}
  | .lidt => {z with IDTR := PrepNmi.idtr false}

def Op.memory : Op → Ram → Ram
  | .ltr => markBusy
  | _ => id

def Op.Switch (op : Op) (s : Cpu) : Prop :=
  op = .lidt → s.TR = DescriptorRead.ktr ∧ PrepNmi.Installed false s.external

variable {s u : Cpu} {z : X86.State Unit}

theorem Op.replay (op : Op) (stable : stablePart u = stablePart s)
    (same : Early.Matches (PrepCert.project s) (PrepCert.project u))
    (g : op.Guard s) (sw : op.Switch s) : op.Guard u ∧ op.Switch u := by
  have tr : u.TR = s.TR := congrArg (·.TR) stable
  have ld : u.LDTR = s.LDTR := congrArg (·.LDTR) stable
  have regs : u.GPR = s.GPR := same.regs
  constructor
  · cases op
    · exact g
    · refine ⟨by rw [regs]; exact g.1,by rw [tr]; exact g.2.1,g.2.2.frame ?_⟩
      apply same.mem.mono
      intro p hp hit
      exact (Nat.not_lt_of_le hit.range.1) (Nat.lt_of_lt_of_le hp.2 (by decide))
    · exact ⟨by rw [regs]; exact g.1,by rw [ld]; exact g.2⟩
    · exact g
  · intro eq
    obtain ⟨task,tables⟩ := sw eq
    refine ⟨tr.trans task,tables.frame (same.mem.mono ?_)⟩
    intro p hp hit
    change 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1202034 at hp
    exact (Nat.not_lt_of_le hit.range.1) (Nat.lt_of_lt_of_le hp.2 (by decide))

theorem Op.context (op : Op) (ctx : PrepNmi.Context true s) (sw : op.Switch s)
    (bank : Backed s.external ⟨0x100000,0x3ff00000⟩) (a : Option AsyncSignal) :
    PrepNmi.Context op.early (op.after (raiseCpuSignal a s)) := by
  have raised := ctx.raise a
  cases op
  · exact lgdt_context raised
  · exact ltr_context raised
  · exact lldt_context raised
  · obtain ⟨task,installed⟩ := sw rfl
    have bk : PrepNmi.Backed false s.external := by
      intro p hp
      apply bank
      change 0x100000 ≤ p.toNat ∧ p.toNat < 0x40000000
      have := hp.range
      omega
    apply lidt_context raised
    · rcases a with _ | (_ | _) <;> exact task
    · rcases a with _ | (_ | _) <;> exact installed
    · rcases a with _ | (_ | _) <;> exact bk

theorem Op.state (op : Op) (h : stablePart s = z) (fetch : beforeFetch z = z)
    (a : Option AsyncSignal) :
    stablePart (op.after (raiseCpuSignal a s)) = op.update z := by
  have eq := raised_state h a
  cases op
  · exact lgdt_state eq fetch
  · exact ltr_state eq fetch
  · exact lldt_state eq fetch
  · exact lidt_state eq fetch

theorem Op.fetch (op : Op) (h : beforeFetch z = z) :
    beforeFetch (op.update z) = op.update z := by
  cases op
  · exact h
  · exact congrArg Op.ltr.update h
  · exact congrArg Op.lldt.update h
  · exact congrArg Op.lidt.update h

theorem Op.returned (op : Op) (h : afterReturn z = z) :
    afterReturn (op.update z) = op.update z := by
  cases op
  · exact h
  · exact congrArg Op.ltr.update h
  · exact congrArg Op.lldt.update h
  · exact congrArg Op.lidt.update h

theorem Op.view (op : Op) (same : Early.Matches (PrepCert.project s) (PrepCert.project u))
    (a : Option AsyncSignal) :
    let t := op.after (raiseCpuSignal a u)
    t.RIP = op.dest ∧ t.GPR = s.GPR ∧
      Frame (fun p => ¬ PrepNmi.Scratch true p) (op.memory s.external) t.external := by
  have regs : (raiseCpuSignal a u).GPR = s.GPR := by
    rcases a with _ | (_ | _) <;> exact same.regs
  have mem : Frame (fun p => ¬ PrepNmi.Scratch true p)
      s.external (raiseCpuSignal a u).external := by
    rcases a with _ | (_ | _) <;> exact same.mem
  cases op
  · exact ⟨rfl,regs,mem⟩
  · exact ⟨rfl,regs,mem.storeBoth 0x1200030 (encodeBusyTssDescLo 0x1202000)⟩
  · exact ⟨rfl,regs,mem⟩
  · exact ⟨rfl,regs,mem⟩

theorem Op.bank (op : Op) (h : Backed s.external ⟨0x100000,0x3ff00000⟩)
    (a : Option AsyncSignal) :
    Backed (op.after (raiseCpuSignal a s)).external ⟨0x100000,0x3ff00000⟩ := by
  have r : Backed (raiseCpuSignal a s).external ⟨0x100000,0x3ff00000⟩ := by
    rcases a with _ | (_ | _) <;> exact h
  cases op
  · exact r
  · exact LoaderSpan.backed_store r 0x1200030 (encodeBusyTssDescLo 0x1202000)
  · exact r
  · exact r

theorem Op.vector (op : Op) (h : VectorBound s) (a : Option AsyncSignal) :
    VectorBound (op.after (raiseCpuSignal a s)) := by
  cases op <;> exact h.raise a

theorem Op.df (op : Op) (h : DirectionFlagClear s.RFLAGS) (a : Option AsyncSignal) :
    DirectionFlagClear (op.after (raiseCpuSignal a s)).RFLAGS := by
  have r : DirectionFlagClear (raiseCpuSignal a s).RFLAGS := by
    rcases a with _ | (_ | _) <;> exact h
  cases op <;> exact r

end Kernel.Proofs.Direct.PrepTables
