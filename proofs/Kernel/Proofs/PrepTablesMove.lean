import Kernel.Proofs.PrepTablesLtr
import Kernel.Proofs.PrepPlanSafety

namespace Kernel.Proofs.Direct.PrepTables

open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.World Kernel.Spec.Execution
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def Op.Guard (op : Op) (s : Cpu) : Prop :=
  match op with
  | .lgdt | .lidt => True
  | .ltr => s.GPR[0].setWidth 16 = 0x30 ∧ SystemTags s.TR ∧ Available s.external
  | .lldt => s.GPR[0].setWidth 16 = 0 ∧ SystemTags s.LDTR

def Op.after : Op → Cpu → Cpu
  | .lgdt => afterLgdt
  | .ltr => afterLtr
  | .lldt => afterLldt
  | .lidt => afterLidt

def Op.next (op : Op) (s : GrubBoot.State) (a : Option AsyncSignal) : GrubBoot.State :=
  {cpu := op.after (raiseCpuSignal a s.cpu), pci := s.pci, index := s.index + 1}

variable {w : InitialWorld} {l : GrubBoot.Loader} {orig : Ram}
variable {e : PlatformEnv} {hw : GrubBoot.Hardware} {s : GrubBoot.State}

theorem Op.noPort (op : Op) (cpu : Cpu) :
    NoPort cpu.traceEventsRev (op.after cpu).traceEventsRev := by
  cases op
  · exact lgdt_noPort _
  · exact ltr_noPort _
  · exact lldt_noPort _
  · exact lidt_noPort _

variable [Kernel.Proofs.NetworkConfig]

theorem Op.execute_at [inst : Bindings] (op : Op) {cpu : Cpu} (pc : cpu.RIP = op.pc)
    (code : Immutable cpu.external) (ctx : PrepNmi.Context true cpu) (guard : op.Guard cpu)
    (armed : IRQ.Armed cpu) (width : inst.processor.config.Max_Linear_Address = 48) :
    X86.Machine.step cpu = some (.next (op.after cpu)) := by
  cases op
  · exact PrepTables.lgdt armed code ctx pc width
  · exact PrepTables.ltr armed code ctx pc width guard.1 guard.2.1 guard.2.2
  · exact PrepTables.lldt armed code ctx pc guard.1 guard.2
  · exact PrepTables.lidt armed code ctx pc width

theorem Op.safe (op : Op) (safe : PrepPlan.Safe w l orig s) (a : Option AsyncSignal) :
    PrepPlan.Safe w l orig (op.next s a) := by
  suffices ∀ cpu : Cpu, cpu.CPL = 0 →
      GrubBoot.PrefixRamPreserved pin w l orig cpu.external →
      (op.after cpu).CPL = 0 ∧ inText (op.after cpu).RIP ∧
        GrubBoot.PrefixRamPreserved pin w l orig (op.after cpu).external by
    have p : (raiseCpuSignal a s.cpu).CPL = 0 := by rcases a with _ | (_ | _) <;> exact safe.ring
    have m : (raiseCpuSignal a s.cpu).external = s.cpu.external := by rcases a with _ | (_ | _) <;> rfl
    obtain ⟨ring,text,ram⟩ := this _ p (m.symm ▸ safe.ram)
    exact ⟨ring,text,ram⟩
  intro cpu ring ram
  cases op
  · exact ⟨ring,show inText 0x2001f8 by unfold inText; decide,ram⟩
  · exact ⟨ring,show inText 0x200254 by unfold inText; decide,busy_safe ram⟩
  · exact ⟨ring,show inText 0x20025a by unfold inText; decide,ram⟩
  · exact ⟨ring,show inText 0x2002e6 by unfold inText; decide,ram⟩

theorem Op.retire (op : Op) (he : EnvValid c6iMetalLayout e) (pc : s.cpu.RIP = op.pc)
    (code : Immutable s.cpu.external) (ctx : PrepNmi.Context true s.cpu)
    (safe : PrepPlan.Safe w l orig s) (guard : op.Guard s.cpu) (a : Option AsyncSignal)
    (armed : letI := GrubBoot.bindings e hw s.pci s.index
             IRQ.Armed (raiseCpuSignal a s.cpu)) :
    PrepPlan.Move e hw a s (op.next s a) ∧ PrepPlan.Safe w l orig (op.next s a) := by
  letI := GrubBoot.bindings e hw s.pci s.index
  have active : GrubBoot.terminal s = false := by
    unfold GrubBoot.terminal
    rw [pc]
    cases op <;> rfl
  have ip : (raiseCpuSignal a s.cpu).RIP = op.pc := by rcases a with _ | (_ | _) <;> exact pc
  have im : Immutable (raiseCpuSignal a s.cpu).external := by rcases a with _ | (_ | _) <;> exact code
  have ok : op.Guard (raiseCpuSignal a s.cpu) := by
    cases op <;> rcases a with _ | (_ | _) <;> exact guard
  have step := op.execute_at ip im (ctx.raise a) ok armed he.1.1
  have log := op.noPort (raiseCpuSignal a s.cpu)
  rw [PrepPlan.raised_trace] at log
  exact ⟨PrepPlan.Move.noPort active step log.empty.1 log.empty.2,op.safe safe a⟩

end Kernel.Proofs.Direct.PrepTables
