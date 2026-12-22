import Kernel.Proofs.FamilyForkNoMemFacts
import Kernel.Proofs.ProcessRunLive

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false

def OfileRefs (q : Addr) : Prop := ∃ j : Fin 128, Window (0x211d60 + 24*j.val) 4 q

def SuccScratch (i c : Fin 16) (q : Addr) : Prop :=
  ForkScratch i q ∨ Window (0x20d210 + 912*c.val) 912 q ∨ Window 0x20d1f4 4 q ∨ OfileRefs q ∨
    Window 0x222ae0 (8296*256) q ∨ Direct.UserMap.leaves c q ∨
    (c6iMetalLayout.slotRange c).contains q

end Kernel.Proofs.Direct.SlotModel.SysTransition

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.SlotModel.SysTransition (SuccScratch ForkScratch OfileRefs)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {rs : Regs} {i c : Fin 16} {x z : View} {m : Ram} {bp : Addr}

theorem tailFrame (diff : i ≠ c) (small : (cwd m i).toNat < 256)
    (bound : Direct.FsRecovery.Bounded m i) :
    Frame (fun q => ¬ Window (0x20d210 + 912*c.val) 912 q ∧ ¬ OfileRefs q ∧
      ¬ Window 0x222ae0 (8296*256) q ∧ ¬ Window 0x123fee0 16 q) m (tailRam m bp i c) := by
  have hc := c.isLt
  intro q hq
  obtain ⟨rec,ofr,ino,stk⟩ := hq
  unfold Window at rec ino stk
  have smallC : (cwd (contextRam m i c) i).toNat < 256 := by rw [context_cwd]; exact small
  have fa := field_nat c (off := 688) (by decide)
  unfold tailRam publishRam
  refine (Frame.afterWrite _ _ _
    (Frame.refl _ : Frame (fun a => ¬ Window (0x20d210 + 912*c.val + 688) 4 a) _ _)
    (by omega) ?_ q (fun h => rec (by unfold Window at h; omega))).trans ?_
  · intro a ha lo hi
    apply ha
    unfold Window
    omega
  refine (Direct.FsRecovery.Fork.output_frame diff (files_bound c small bound) bp q ⟨⟨?_,?_⟩,?_⟩).trans
    ((cwd_frame c smallC q ⟨?_,?_,?_⟩).trans (context_frame m i c q ⟨?_,?_⟩))
  · omega
  · intro j hj
    by_cases lo : q.toNat < 0x211d60 + 24*j
    · exact .inl lo
    by_cases hi : 0x211d60 + 24*j + 4 ≤ q.toNat
    · exact .inr hi
    exact (ofr ⟨⟨j,hj⟩,by unfold Window; first | omega | (simp only; omega)⟩).elim
  · omega
  all_goals (unfold Window; omega)

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem successFrame (live : ForkLive w rs i c x z)
    (ok : Direct.UserImage.acceptable (copyRam x.ram) i c) :
    ∃ m : Ram, Frame (fun q => Inputs q ∧ ¬ SuccScratch i c q) x.ram m ∧
      Frame Inputs (memStore m (SysTransition.raxCell i)
        ((memLoad x.ram 0x20d1f4 32).setWidth 64)) z.ram := by
  obtain ⟨y,t,eq,⟨z',⟨y',post,res⟩,_,tram⟩,mt,_⟩ := live
  have hs : ∃ y2 z2 bp, ForkStages rs i c y' y2 z2 bp z' := by
    rcases res with ⟨_,_,s⟩ | ⟨bad,_,_⟩
    · exact s
    · rw [eq] at bad
      exact (bad ok).elim
  obtain ⟨y2,z2,bp,st⟩ := hs
  have done := st.done
  have hc := c.isLt
  have cnt := Direct.UserImage.counter_nat c
  refine ⟨z'.ram,?_,?_⟩
  · intro q hq
    obtain ⟨inp,sc⟩ := hq
    have nf : ¬ ForkScratch i q := fun h => sc (.inl h)
    have nrec : ¬ Window (0x20d210 + 912*c.val) 912 q := fun h => sc (.inr (.inl h))
    have npid : ¬ Window 0x20d1f4 4 q := fun h => sc (.inr (.inr (.inl h)))
    have nref : ¬ OfileRefs q := fun h => sc (.inr (.inr (.inr (.inl h))))
    have nino : ¬ Window 0x222ae0 (8296*256) q := fun h => sc (.inr (.inr (.inr (.inr (.inl h)))))
    have nleaf : ¬ Direct.UserMap.leaves c q := fun h => sc (.inr (.inr (.inr (.inr (.inr (.inl h))))))
    have nslot : ¬ (c6iMetalLayout.slotRange c).contains q :=
      fun h => sc (.inr (.inr (.inr (.inr (.inr (.inr h))))))
    have nstk : ¬ Window 0x123fe50 200 q := fun h => nf (.inl h)
    unfold Window at nrec npid nstk
    rw [done.ram]
    refine (tailFrame st.diff st.small st.bound q ⟨?_,nref,nino,?_⟩).trans
      ((st.root.frame q ⟨?_,?_⟩).trans ((st.child.frame q ⟨?_,?_,?_⟩).trans
        ((post.frame q ⟨?_,nleaf,nslot,?_⟩).trans ?_)))
    all_goals first
      | (unfold Window; omega)
      | (unfold Direct.UserImage.scratch Window; omega)
      | (rw [cnt]; unfold Window; omega)
      | skip
    rw [eq]
    exact call_frame _ _ q (by unfold awayCall Window; omega)
  · have ins : Inside (Window 0x20d1f4 4) (0x20d1f4 : Addr) 4 :=
      ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
    have ins2 : Inside awayCall (0x20d1f4 : Addr) 4 := ⟨by decide,by decide,fun q lo hi => by
      unfold awayCall Window
      simp only [BitVec.reduceToNat] at lo hi
      omega⟩
    have counter : memLoad y'.ram 0x20d1f4 32 = memLoad x.ram 0x20d1f4 32 := by
      rw [(image_counter post).load (n := 32) ins,eq]
      exact (call_frame x.ram _).load (n := 32) ins2
    rw [← counter,← done.ax,← tram]
    exact mt.mem

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
