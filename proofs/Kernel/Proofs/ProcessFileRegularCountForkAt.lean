import Kernel.Proofs.ProcessFileRegularCountFork
import Kernel.Proofs.ProcessFileRegularResult
import Kernel.Proofs.ProcessFilesForkComplete
import Kernel.Proofs.ProcessFileRegularCountMode
import Kernel.Proofs.ProcessFileRegularForkRow

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Direct.ProcessRun (field_nat field_load)
open SlotModel.SysTransition (OutsideCall ForkNM scratch_off)
open SlotModel.ProcessRun (fork_stack_frame call_frame awayCall copyRam beforeInstall)
open SlotModel.ProcessRun.Family (tables_stage)
open SlotModel.Schedule (stateWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b d : PlatformState}
  {j t : Nat} {ip v : Addr} {p c : Fin 16} {m n : Ram} {q : Addr}

private theorem source (p : Fin 16) (h : support q) : ForkNM p q := by
  have := inside h
  refine ⟨FsRun.Records.input ⟨by omega,by omega⟩,?_,scratch_off (by omega) (by omega) ?_⟩
  · unfold OutsideCall Schedule.OutsideTF Window
    rw [Schedule.procTF_nat]
    rcases h with (inode | ⟨k,row⟩ | ⟨i,cwd⟩) | ⟨i,state⟩
    · omega
    · unfold Window at row; omega
    · unfold Window at cwd; by_cases lt : i.val < p.val <;> omega
    · unfold Window at state; by_cases lt : i.val < p.val <;> omega
  rcases h with (inode | ⟨k,row⟩ | ⟨i,cwd⟩) | ⟨i,state⟩
  · omega
  · unfold Window at row; omega
  · unfold Window at cwd; by_cases lt : i.val < p.val <;> omega
  · unfold Window at state; by_cases lt : i.val < p.val <;> omega

private theorem copyFields {x y : View} (ram : x.ram = copyRam m)
    (post : Direct.UserImage.Post p c x y) : Frame support m y.ram := by
  intro q h
  have := inside h
  have high : ¬ Window (Direct.UserImage.counter c).toNat 8 q := by
    rw [Direct.UserImage.counter_nat]
    unfold Window
    rcases h with (inode | ⟨k,row⟩ | ⟨i,cwd⟩) | ⟨i,state⟩
    · omega
    · unfold Window at row; omega
    · unfold Window at cwd; by_cases lt : c.val < i.val <;> omega
    · unfold Window at state; by_cases lt : c.val < i.val <;> omega
  refine (post.low (by omega) (by unfold Direct.UserImage.scratch Window; omega) high).trans ?_
  rw [ram]
  exact call_frame _ _ q (by unfold awayCall Window; omega)

private theorem supportState (fr : Frame support m n) (i : Fin 16) :
    stateWord n i = stateWord m i := by
  apply fr.load
  unfold Inside
  rw [field_nat i (by decide)]
  exact ⟨by omega,by omega,fun _ lo hi => .inr ⟨i,lo,hi⟩⟩

private theorem setup (fr : Frame (beforeInstall c) m n)
    (was : stateWord m c = 0) (free : stateWord n c = 0)
    (parent : stateWord m p = 1) (old : account m) :
    account n ∧ active n p ∧ ¬ active n c := by
  have states (i : Fin 16) : stateWord n i = stateWord m i := by
    by_cases eq : i = c
    · subst i; exact free.trans was.symm
    have ne : i.val ≠ c.val := fun h => eq (Fin.ext h)
    apply fr.load
    unfold Inside
    rw [field_nat i (by decide)]
    refine ⟨by omega,by omega,?_⟩
    intro q lo hi
    unfold beforeInstall Window
    refine ⟨?_,?_,?_⟩ <;> omega
  have files : Frame fields m n := by
    apply fr.mono
    intro q h
    have := inside (p := q) (.inl h)
    unfold beforeInstall Window
    rcases h with inode | ⟨k,row⟩ | ⟨i,cwd⟩
    · refine ⟨?_,?_,?_⟩ <;> omega
    · unfold Window at row
      refine ⟨?_,?_,?_⟩ <;> omega
    unfold Window at cwd
    by_cases lt : c.val < i.val <;> refine ⟨?_,?_,?_⟩ <;> omega
  refine ⟨keptFields old files ?_,.inl ((states p).trans parent),?_⟩
  · intro i
    unfold active
    rw [states i]
  unfold active
  rw [free]
  decide

open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.Proc (inodeRefs)
open SlotModel.ProcessRun (openRefs_addr tailRam)

theorem throughMeta (fr : Frame FsRun.Metadata m n) (prior : vacant m) : vacant n := by
  intro u high zero
  refine viaPrefix u (fr.mono ?_) prior high zero
  intro q hq
  have := inodeAddr_bounds u.isLt
  unfold prefixBytes Window at hq
  exact .inr ⟨by omega,by omega⟩

private theorem incrementType {v : BitVec 32} (small : v.toNat < 256) (old : vacant m) :
    vacant (memStore m (inodeRefs v) (memLoad m (inodeRefs v) 32 + 1)) := by
  intro u high zero
  have addr := openRefs_addr small
  have start := inodeAddr_toNat small
  have loc := inodeAddr_toNat u.isLt
  refine viaPrefix u ?_ old high zero
  refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
  intro q hq lo hi
  unfold prefixBytes Window at hq
  by_cases earlier : u.val ≤ v.toNat <;> omega

variable [Kernel.Proofs.NetworkConfig]

theorem forkBoth (resume : AfterAnswer both) : CallRow both (fun nr => nr = 22) := by
  refine forkSaved replyBoth ?_ ?_ resume
  · intro i a r fr old
    exact stableBoth (fr.mono fun _ h => source i h) old
  intro w e sig b j p h x c f d ent fa free userF childFree stages _ old
  obtain ⟨_,v,_,u,bp,t,_,eq,loaded,st,pr,_,store,mt,_⟩ := stages
  have saved := userF.mono (fun _ h => source p h)
  have before : Frame FsRun.TableBytes f.cpu.external u.ram := by
    intro q hq
    obtain ⟨aw,out,ch,root⟩ := tables_stage (c := c) q hq
    rw [st.root.ram]
    refine (SlotModel.ProcessRun.root_frame _ c _ q root).trans ((st.child.frame q ch).trans
      ((loaded.frame q out).trans ?_))
    rw [eq]
    exact call_frame _ _ q aw
  have prior := (forkSourceTables userF).trans before
  have rt := ent.src.resources.tables.of_present prior pr
  have empty (fd : Fin 32) : (ramReadU16 u.ram (Transport.fdAddr FsRun.lm c fd)).toNat = 0 := by
    have same := LoaderSpan.word32 before _ (FsRun.TableBytes.fd c fd).byte
    rw [FsRun.fd_low,same,← FsRun.fd_low]
    exact forkChildEmpty ent fa free userF fd
  have copied : Frame support f.cpu.external v.ram := copyFields eq loaded
  have run : stateWord v.ram p = 1 :=
    (supportState (saved.trans copied) p).trans
      ((field_load _ p (off := 688) (by decide)).trans (congrArg UInt32.toBitVec ent.src.user.runnable))
  have zero : stateWord v.ram c = 0 := (supportState copied c).trans childFree
  obtain ⟨staged,parent,unused⟩ := setup (st.child.to_install st.root) zero
    (st.child.prepared.frame st.root.roles).free run (stable (saved.trans copied) old.1)
  have after : both (tailRam u.ram bp p c) := by
    refine ⟨forkTail rt pr st.diff st.small st.bound empty parent unused bp staged,?_⟩
    exact Regular.forkTail throughMeta incrementType
      (throughMeta (prior.mono fun _ hp => .inl hp) old.2) st.diff st.small st.bound bp
  rw [← st.done.ram] at after
  refine replyBoth (i := p) ?_ after
  intro q hq
  have last := mt.mem q hq.1
  rw [store] at last
  exact last.trans (SlotModel.SysSeek.storeFrame p t.ram t.regs[0] q hq.2)

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
