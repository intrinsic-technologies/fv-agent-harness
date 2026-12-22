import Kernel.Proofs.PrepJoinFx
import Kernel.Proofs.PrepJoinTables
import Kernel.Proofs.PrepQuietSetup
import Kernel.Proofs.PrepRamLayout

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepJoin
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {hw : Hardware}
variable {cpu : RamState} {s t : GrubBoot.State} {m r : Ram}

namespace Fp

omit [Kernel.Proofs.NetworkConfig] in
theorem afterCall (post : PrepCert.Matches (returned (PrepCert.project s.cpu))
    (PrepCert.project t.cpu)) :
    t.cpu.RIP = 0x2074c4 ∧ t.cpu.GPR[4] = 0x123fff8 ∧
    WordAt t.cpu.external 0x123fff8 0x20033a ∧
    Frame (fun p => Outside 0x123fff8 0x1240000 p ∧ ¬ PrepCert.Scratch p)
      s.cpu.external t.cpu.external := by
  have mem : Frame (fun p => ¬ PrepCert.Scratch p)
      (memStore s.cpu.external 0x123fff8 (0x20033a#64)) t.cpu.external := post.mem
  refine ⟨post.pc,?_,(WordAt.write _ _ _).frame mem ?_,?_⟩
  · change (PrepCert.project t.cpu).regs[4] = _
    rw [post.regs]
    change (Vector.set s.cpu.GPR 4 0x123fff8)[4] = _
    simp
  · have away : ∀ j : Fin 8, ¬ PrepCert.Scratch ((0x123fff8 : Addr) + BitVec.ofNat 64 j.val) := by
      unfold PrepCert.Scratch
      decide
    exact fun j hj => away ⟨j,hj⟩
  · refine Frame.trans ?_ (mem.mono fun _ hp => hp.2)
    apply Frame.afterWrite _ _ _ (Frame.refl _) (by decide)
    intro p hp lo hi
    change 0x123fff8 ≤ p.toNat at lo
    change p.toNat < 0x1240000 at hi
    have := hp.1
    unfold Outside at this
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem preserve (f : Frame (fun p => Outside 0x123fff8 0x1240000 p ∧ ¬ PrepCert.Scratch p) m r) :
    Frame PrepRam.Keep m r ∧ Frame PrepMemory.away m r := by
  constructor
  · apply f.mono
    intro p hp
    have out := hp.stack
    exact ⟨by unfold Outside at *; omega,hp.1⟩
  · apply f.mono
    intro p hp
    unfold PrepMemory.away at hp
    unfold Outside PrepCert.Scratch
    omega

end Fp

structure AtLoader (w : InitialWorld) (e : PlatformEnv) (l : Loader) (hw : Hardware)
    (m : Ram) (t : GrubBoot.State) : Prop where
  input : l.Valid w e t.cpu.external
  prepare : ∃ r, PrepRam.AtPrepare l r (PrepCert.project t.cpu)
  ready : PrepQuiet.Ready w e l hw m t
  pci : t.pci = {}
  high : Backed t.cpu.external ⟨0x100000000,0x3f00000000⟩
  pool : Frame c6iMetalLayout.ramfsPool.contains m t.cpu.external
  base : WordAt t.cpu.external 0x20d000 0x100000000
  tags : PrepRam.Tags l t.cpu.external
  tables : TableImage m t.cpu.external

theorem passMetadata (long : LongEntry pin l e cpu) (f : Frame PrepMemory.away cpu.external r) :
    Backed r ⟨0x100000000,0x3f00000000⟩ ∧
    Frame c6iMetalLayout.ramfsPool.contains cpu.external r ∧ WordAt r 0x20d000 0x100000000 ∧
    PrepRam.Tags l r := by
  refine ⟨LoaderSpan.backed_frame (PrepRam.long_backing long).2 (f.mono ?_),f.mono ?_,
    (PrepRam.long_poolBase long).frame f ?_,(PrepRam.long_tags long).frame (f.mono ?_)⟩
  · intro p hp
    exact .inr (Nat.le_trans (by decide : 0x1600000 ≤ 0x100000000) hp.1)
  · intro p hp
    exact .inr (Nat.le_trans (by decide : 0x1600000 ≤ 0x100000000) hp.1)
  · have hit : ∀ j : Fin 8, PrepMemory.away ((0x20d000 : Addr) + BitVec.ofNat 64 j.val) := by
      unfold PrepMemory.away
      decide
    exact fun j hj => hit ⟨j,hj⟩
  · intro p hp
    exact .inl (Nat.lt_of_lt_of_le hp.2 (by decide))

theorem toLoader (i : PrepPlan.Inputs w e l hw cpu) :
    Stage e hw (PrepPlan.Safe w l cpu.external) (PrepPlan.initial cpu)
      (AtLoader w e l hw cpu.external) := by
  apply (Early.program i).bind
  rintro s ⟨⟨_,call⟩,pci,bank,tables,outside⟩
  apply (Fp.restore i.env call bank).bind
  rintro t ⟨r,m⟩
  obtain ⟨ip,sp,ret,frame⟩ := Fp.afterCall m
  obtain ⟨keep,away⟩ := Fp.preserve frame
  have off : Frame PrepMemory.away cpu.external t.cpu.external := outside.trans away
  have loader := PrepMemory.loader_away i.loader off
  have tags := (passMetadata i.long off).2.2.2
  have h : PrepQuiet.Ready w e l hw cpu.external t :=
    ⟨r.safe,r.boundary,r.context,r.fixed,fun j hj => (r.upper j hj).trans (call.upper j hj),
      r.backed bank,r.df.trans call.df,r.flags.trans call.flags⟩
  apply (PrepCert.callPrepareStage i.env r.boundary r.safe r.context r.fixed loader h.bank
    tags ip sp ret).weaken
  rintro u ⟨k,atPrep⟩
  obtain ⟨high,pool,base,loaded⟩ := passMetadata i.long (off.trans atPrep.outside)
  exact ⟨atPrep.loader loader,⟨_,atPrep⟩,h.retained k,k.pci.trans (r.pci.trans pci),high,
    pool,base,loaded,tables.frame (keep.trans atPrep.keep)⟩

end Kernel.Proofs.Direct.PrepJoin
