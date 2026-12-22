import Kernel.Proofs.RngExit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Rng
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open Kernel.Spec.Elf

variable {w : InitialWorld} {e : PlatformEnv} {b c b₀ : PlatformState}
variable {sig : SignalSchedule} {i n : Nat}

structure Prefix (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b₀ : PlatformState) (n : Nat) (b : PlatformState) : Prop where
  run : runWith e sig b₀ n = (b,List.replicate n {})
  boundary : Boundary w e b
  cover : CoveredPrefix e sig b₀ n
  frame : Frame (Fixed w) b₀.cpu.external b.cpu.external
  step : b.stepNum = n
  clock : b.tsc = e.clock.sample n
  nic : b.nic = b₀.nic
  cursor : b.rxCursor = b₀.rxCursor
  clear : ¬ Resume.Pending b

theorem Prefix.actual (h : Prefix w e sig b₀ n b) : traceWith e sig b₀ n = b :=
  congrArg Prod.fst h.run

theorem Prefix.next {o} (h : Prefix w e sig b₀ n b) (edge : Edge e sig n b c o)
    (ord : Ordinary w e sig n b c o) (hn : sig n ≠ some .nmi) :
    Prefix w e sig b₀ (n+1) c := by
  obtain ⟨rfl,_,d,rt,_⟩ := ord
  obtain ⟨hs,hc⟩ := edge.clock h.step h.clock
  obtain ⟨nic,_,_,cursor,mem,_⟩ := raised_fields (sig n) b
  refine ⟨?_,rt.post,(edge.actual h.actual h.cover).1,h.frame.trans ?_,hs,hc,
    rt.nic.trans (nic.trans h.nic),rt.cursor.trans (cursor.trans h.cursor),?_⟩
  · rw [runWith_succ,h.run]
    dsimp only
    rw [show Kernel.Proofs.Checked.Platform.step e (raiseSignal (sig n) b) = .next c {} from edge,
      List.replicate_succ']
  · rw [← mem]; exact rt.fixedMemory
  · intro pend
    rcases (Resume.pending_raised _ _).mp (rt.pending.symm.trans pend) with go|⟨_,pend'⟩
    · exact hn go
    · exact h.clear pend'

def Outcome (e : PlatformEnv) (b₀ : PlatformState) :=
  Post b₀.cpu.GPR b₀.cpu.external (baByte e.bootSeed)

theorem boot_certificate (hb : Booted pin w e b) : Cert 54 (view b) (Outcome e b) := by
  have start := entry hb
  have sp : b.cpu.GPR[4] = 0x123fff8 := by
    have eq := start.rsp
    rw [hb.1.1.layoutIsC6iMetal] at eq
    exact eq
  unfold view
  rw [start.rip,start.flags]
  exact certificate _ _ sp (seeded_boot hb)

end Kernel.Proofs.Direct.Rng
