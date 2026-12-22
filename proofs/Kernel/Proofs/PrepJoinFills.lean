import Kernel.Proofs.PrepJoinFillSetup
import Kernel.Proofs.PrepJoinRep

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepJoin.Early
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot EntryRestore.Rep.Prep
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

variable {w : InitialWorld} {l : Loader} {orig : Ram} {e : PlatformEnv} {hw : Hardware}
variable {z : X86.State Unit} {s : GrubBoot.State} {j : BootFill} {pc : Addr}

theorem fill (he : EnvValid c6iMetalLayout e) (h : Ready w l orig e hw z s)
    (ip : s.cpu.RIP = pc) (es : z.ES = mkNullSeg false)
    (setup : ∀ x, Block (atPc x pc) (AtFill j x.ram)) (mode : j.early = true) :
    Stage e hw (PrepPlan.Safe w l orig) s (fun t =>
      Ready w l orig e hw z t ∧ t.cpu.RIP = j.endPc ∧ j.filled j.count t.cpu.external ∧
      Frame (fun p => ¬ j.area p ∧ ¬ PrepNmi.Scratch true p) s.cpu.external t.cpu.external) := by
  apply (setup (PrepCert.project s.cpu) he h ⟨ip,rfl,rfl,Frame.refl _⟩).bind
  rintro u ⟨hu,y,out,my⟩
  obtain ⟨cur,ram⟩ := out.cursor my hu es
  apply (Repeated.early he hu cur mode).weaken
  rintro t ⟨ht,dest,bytes,frame⟩
  exact ⟨ht,dest,bytes,(ram.mono fun p (hp : ¬ j.area p ∧ ¬ PrepNmi.Scratch true p) => hp.2).trans frame⟩

theorem zeroIdt (he : EnvValid c6iMetalLayout e) (h : Ready w l orig e hw z s)
    (ip : s.cpu.RIP = 0x20025a) (es : z.ES = mkNullSeg false) :
    Stage e hw (PrepPlan.Safe w l orig) s (fun t =>
      Ready w l orig e hw z t ∧ t.cpu.RIP = 0x20026b ∧
      Bytes t.cpu.external 0x1201000 4096 (fun _ => 0) ∧
      Frame (fun p => ¬ Window 0x1201000 4096 p ∧ ¬ PrepNmi.Scratch true p)
        s.cpu.external t.cpu.external) :=
  fill he h ip es setupIdt rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem program_frame (m : Ram) :
    Frame (fun p => ¬ Window 0x1202000 104 p) m (programTss m) := by
  unfold programTss
  refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _
    (Frame.afterWrite _ _ _ (Frame.refl _) (by decide) ?_) (by decide) ?_)
    (by decide) ?_) (by decide) ?_
  all_goals
    intro p hp lo hi
    simp only [BitVec.reduceToNat] at lo hi
    unfold Window at hp
    omega

def OffTask (p : Addr) : Prop := ¬ Window 0x1202000 0x2069 p ∧ ¬ PrepNmi.Scratch true p

structure TaskImage (m r : Ram) : Prop where
  fields : ∃ a, Bytes a 0x1202000 104 (fun _ => 0) ∧
    Frame (Window 0x1202000 104) (programTss a) r
  bitmap : Bytes r 0x1202068 8193 (fun _ => 0xff)
  frame : Frame OffTask m r

theorem prepareTask (he : EnvValid c6iMetalLayout e) (h : Ready w l orig e hw z s)
    (ip : s.cpu.RIP = 0x2001f8) (es : z.ES = mkNullSeg false) :
    Stage e hw (PrepPlan.Safe w l orig) s (fun t =>
      Ready w l orig e hw z t ∧ t.cpu.RIP = 0x20024d ∧ TaskImage s.cpu.external t.cpu.external) := by
  apply (fill he h ip es setupTss rfl).bind
  rintro a ⟨ha,ia,zero,fa⟩
  apply (tssWrites (PrepCert.project a.cpu) he ha ⟨ia,rfl,rfl,Frame.refl _⟩).bind
  rintro b ⟨hb,y,⟨pc,ram⟩,my⟩
  have fb : Frame (fun p => ¬ PrepNmi.Scratch true p) (programTss a.cpu.external)
      b.cpu.external := by
    rw [← show y.ram = programTss a.cpu.external from ram]
    exact my.mem
  have ib : b.cpu.RIP = 0x20023d := my.pc.trans pc
  apply (fill he hb ib es setupIo rfl).weaken
  rintro t ⟨ht,it,ones,ft⟩
  change Frame (fun p => ¬ Window 0x1202000 104 p ∧ ¬ PrepNmi.Scratch true p)
    s.cpu.external a.cpu.external at fa
  change Frame (fun p => ¬ Window 0x1202068 8193 p ∧ ¬ PrepNmi.Scratch true p)
    b.cpu.external t.cpu.external at ft
  refine ⟨ht,it,⟨a.cpu.external,zero,?_⟩,ones,?_⟩
  · intro p hp
    have away : ¬ PrepNmi.Scratch true p := BootFill.offScratch .tss p hp
    have pre : ¬ Window 0x1202068 8193 p := by unfold Window at *; omega
    exact (ft p ⟨pre,away⟩).trans (fb p away)
  · intro p hp
    obtain ⟨out,away⟩ := hp
    have first : ¬ Window 0x1202000 104 p := by unfold Window at *; omega
    have last : ¬ Window 0x1202068 8193 p := by unfold Window at *; omega
    exact (ft p ⟨last,away⟩).trans ((fb p away).trans
      ((program_frame _ p first).trans (fa p ⟨first,away⟩)))

end Kernel.Proofs.Direct.PrepJoin.Early
