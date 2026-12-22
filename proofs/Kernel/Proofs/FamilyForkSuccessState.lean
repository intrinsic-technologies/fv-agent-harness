import Kernel.Proofs.FamilyForkSuccessTables
import Kernel.Proofs.FamilyForkSuccessChild
import Kernel.Proofs.FamilyForkTameEndpoint

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat cell OutsideTF)
open Kernel.Proofs.Direct.SlotModel.SysTransition (OutsideCall ForkNM ForkScratch SuccNM SuccScratch
  trapWord AnswerWords)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {rs : Regs} {i c : Fin 16} {f d : PlatformState} {m : Ram}

theorem tables_stage (q : Addr) (hq : FsRun.TableBytes q) :
    awayCall q ∧ Direct.UserImage.outside c q ∧ childOutside c q ∧ outsideRoot c q := by
  have hc := c.isLt
  have lt := (SlotInit.bounds c 3 (by decide)).1
  have sb := (Kernel.Spec.Layout.c6iMetalLayout_slotBounds c).1
  have cnt := Direct.UserImage.counter_nat c
  have rg : (0x20d000 ≤ q.toNat ∧ q.toNat < 0x20d008) ∨
      (∃ j : Fin 16, 0x20d210 + 912*j.val + 776 ≤ q.toNat ∧ q.toNat < 0x20d210 + 912*j.val + 904) ∨
      (0x211d60 ≤ q.toNat ∧ q.toNat < 0x629300) := by
    rcases hq with md | ⟨j,h⟩ | ⟨j,h⟩ | ⟨j,h⟩
    · unfold FsRun.Metadata Window at md
      rcases md with md | md
      · exact .inl md
      · exact .inr (.inr ⟨by omega,by omega⟩)
    · unfold Window at h
      exact .inr (.inl ⟨j,h⟩)
    all_goals
      have := j.isLt
      unfold Window at h
      exact .inr (.inr ⟨by omega,by omega⟩)
  refine ⟨?_,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_⟩⟩
  all_goals
    first
    | (unfold awayCall Window; rcases rg with h | ⟨j,h⟩ | h <;> omega)
    | (unfold Direct.UserImage.scratch Window; rcases rg with h | ⟨j,h⟩ | h <;> omega)
    | (unfold Direct.UserMap.leaves Window; rcases rg with h | ⟨j,h⟩ | h <;> omega)
    | (intro hs; have := hs.1; rcases rg with h | ⟨j,h⟩ | h <;> omega)
    | (rw [cnt]; unfold Window; rcases rg with h | ⟨j,h⟩ | h <;>
        first | omega | (have := j.isLt; by_cases e : j.val = c.val <;> omega))
    | (unfold Window; rcases rg with h | ⟨j,h⟩ | h <;>
        first | omega | (have := j.isLt; by_cases e : j.val = c.val <;> omega))

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem successRuntimeAt (rtF : FsRun.RuntimeTables w f.cpu.external)
    (stages : ChosenStages w rs i c (view f) (view d)) (presD : Direct.Present d.cpu.external)
    (empty : ∀ fd, (ramReadU16 f.cpu.external (fdAddr FsRun.lm c fd)).toNat = 0) :
    FsRun.RuntimeTables w d.cpu.external := by
  obtain ⟨y,v,a,u,bp,t,s,eq,post,st,presU,_,sram,mt,_⟩ := stages
  have tabFU : Frame FsRun.TableBytes f.cpu.external u.ram := by
    intro q hq
    obtain ⟨aw,out,ch,rt⟩ := tables_stage (c := c) q hq
    rw [st.root.ram]
    refine (root_frame _ c _ q rt).trans ((st.child.frame q ch).trans ((post.frame q out).trans ?_))
    rw [eq]
    exact call_frame _ _ q aw
  have rtU := rtF.of_present tabFU presU
  have emptyU : ∀ fd, (ramReadU16 u.ram (fdAddr FsRun.lm c fd)).toNat = 0 := by
    intro fd
    have ins : Inside FsRun.TableBytes (Transport.fdAddr FsRun.lm c fd) 4 := by
      have := c.isLt
      have := fd.isLt
      rw [Registry.fd_address]
      change Inside FsRun.TableBytes (BitVec.ofNat 64 (0x20d210 + 912 * c.val + (776 + 4 * fd.val))) 4
      unfold Inside
      rw [addr_nat (by omega)]
      refine ⟨by omega,by omega,fun q lo hi => .inr (.inl ⟨c,?_⟩)⟩
      unfold Window
      omega
    have w32 : ramReadU32 u.ram (fdAddr FsRun.lm c fd) = ramReadU32 f.cpu.external
        (fdAddr FsRun.lm c fd) := LoaderSpan.word32 tabFU _ fun j hj => ins.byte j hj
    rw [FsRun.fd_low,w32,← FsRun.fd_low]
    exact empty fd
  have rtT : FsRun.RuntimeTables w t.ram := by
    rw [st.done.ram]
    exact tailRuntime rtU presU st.diff st.small emptyU
  have ra := SysTransition.rax_nat i
  have rtS : FsRun.RuntimeTables w s.ram := by
    rw [sram]
    refine rtT.fields ?_ fun q _ _ h => memStore_isSome _ _ _ _ h
    refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
    intro q hq lo hi
    have := i.isLt
    rcases hq with md | ⟨j,h⟩ | ⟨j,h⟩ | ⟨j,h⟩
    · unfold FsRun.Metadata Window at md
      omega
    all_goals
      have := j.isLt
      unfold Window at h
      first | omega | (by_cases e : j.val = i.val <;> omega)
  exact rtS.of_present (mt.mem.mono fun _ hq => hq.records.input) presD

omit [Kernel.Proofs.NetworkConfig] in
theorem successUserFrame {u : PlatformState}
    (userF : Frame (ForkNM i) u.cpu.external f.cpu.external)
    (live : ForkLive w rs i c (view f) (view d))
    (ok : Direct.UserImage.acceptable (copyRam f.cpu.external) i c) :
    Frame (SuccNM i c) u.cpu.external d.cpu.external ∧
    ∃ m : Ram, Frame (fun q => Inputs q ∧ ¬ SuccScratch i c q) f.cpu.external m ∧
      Frame Inputs (memStore m (SysTransition.raxCell i)
        ((memLoad f.cpu.external 0x20d1f4 32).setWidth 64)) d.cpu.external := by
  obtain ⟨m,toM,fromM⟩ := successFrame live ok
  have ra := SysTransition.rax_nat i
  have store : Frame (OutsideCall i) m
      (memStore m (SysTransition.raxCell i) ((memLoad f.cpu.external 0x20d1f4 32).setWidth 64)) := by
    refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
    intro q hq lo hi
    apply hq.1
    unfold Window
    rw [procTF_nat]
    omega
  refine ⟨fun q hq => ?_,m,toM,fromM⟩
  exact ((fromM q hq.1).trans (store q hq.2.1)).trans
    ((toM q ⟨hq.1,hq.2.2⟩).trans (userF q ⟨hq.1,hq.2.1,fun h => hq.2.2 (.inl h)⟩))

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
