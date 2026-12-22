import Kernel.Proofs.ProcessFileRegularForkRow
import Kernel.Proofs.ProcessFileRegularLiveRow
import Kernel.Proofs.FsRecoveryForkEndpoints
import Kernel.Proofs.FamilyForkSuccessTables

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.SysSeek (ReadByte onReads storeFrame)
open SlotModel.SysTransition (SuccNM succ_off_records scratch_off scratch_tables)
open SlotModel.DwordCompare.Write (position)
open SlotModel.ProcessRun (cwd contextRam filesRam tailRam cwdKeep cwdKeep_frame context_frame
  outsideContext context_cwd contextRuntime contextPresent cwdRuntime files_bound files_fds
  published_frame root_frame call_frame)
open SlotModel.ProcessRun.Family (tables_stage)
open SlotModel.FsRecovery.Close (ObjectArea Survivors)
open Direct.FsRecovery.Fork (output output_files)
open ProcessView.Files (Description)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {m n : Ram} {p c : Fin 16}

private theorem inheritedRows {w : InitialWorld} (rt : FsRun.RuntimeTables w m)
    (pr : Direct.Present m) (diff : p ≠ c) (small : (cwd m p).toNat < 256)
    (bound : Direct.FsRecovery.Bounded m p)
    (empty : ∀ f, (ramReadU16 m (Transport.fdAddr FsRun.lm c f)).toNat = 0)
    (bp : Addr) : Survivors m (tailRam m bp p c) := by
  have hi : (cwd (contextRam m p c) p).toNat < 256 := by rw [context_cwd]; exact small
  have rtC := contextRuntime (i := p) (c := c) rt
  have bal := (cwdRuntime (c := c) rtC (contextPresent pr) hi).1.balanced
  have before : Frame ObjectArea m (filesRam m p c) := by
    refine Frame.trans (m' := contextRam m p c) ((context_frame m p c).mono ?_)
      ((cwdKeep_frame (c := c) hi).mono ?_)
    · intro q h
      unfold ObjectArea at h
      unfold outsideContext Window
      constructor <;> omega
    intro q h
    unfold ObjectArea at h
    unfold cwdKeep Window
    refine ⟨?_,?_,?_⟩ <;> omega
  have after : Frame ObjectArea (output (filesRam m p c) bp p c) (tailRam m bp p c) := by
    apply (published_frame _ c).mono
    intro q h
    unfold ObjectArea at h
    unfold Window
    omega
  have vacant (f : Fin 32) :
      (ramReadU16 (filesRam m p c) (Transport.fdAddr FsRun.lm c f)).toNat = 0 := by
    have same := SlotModel.ProcessRun.same_entry (files_fds c c small) f
    rw [← Direct.FsRecovery.entry_number,same,Direct.FsRecovery.entry_number]
    exact empty f
  refine (Survivors.of_frame before).trans (Survivors.trans ?_ (Survivors.of_frame after))
  intro k busy
  obtain ⟨zero,kind,obj⟩ := output_files diff (files_bound c small bound) vacant bal bp k
  exact ⟨fun z => busy (zero.mpr z),kind,obj⟩

private theorem forkPosition (fr : Frame (SuccNM p c) m n) (o : Description) :
    position n o = position m o := by
  have base : (ofileAddr o.val).toNat = 0x211d60 + 24*o.val := FsRun.file_nat o.isLt
  unfold position
  apply fr.load (n := 64)
  refine Inside.plus (a := ofileAddr o.val) (k := 16) (by omega) (by omega) ?_
  intro q lo hi
  have hp : ReadByte q := .inr ⟨by omega,by omega⟩
  have away := onReads p hp
  refine ⟨away.1,away.2,succ_off_records (by omega) (by omega) (by omega) (by omega) ?_
    (by omega)⟩
  rintro ⟨other,word⟩
  unfold Window at word
  by_cases small : other.val ≤ o.val <;> omega

private theorem keptTables (fr : Frame FsRun.TableBytes m n) : Survivors m n := by
  intro k live
  rw [FsRun.TableBytes.ofile fr] at live ⊢
  exact ⟨live,rfl,rfl⟩

variable [Kernel.Proofs.NetworkConfig]

theorem forkHandler (occ : AtUser Occupied) (answer : AfterAnswer LiveTables) :
    Handler (fun nr => nr = 22) := by
  apply handlerOfLive (select := fun nr => nr = 22) occ
  refine forkSaved LiveTables.replyFrame ?_ ?_ answer
  · intro i a r fr old
    apply old.frame
    refine fr.mono ?_
    intro q hp
    have away := onReads i hp
    refine ⟨away.1,away.2,?_⟩
    rcases hp with tab | row
    · exact scratch_tables q tab
    exact scratch_off (by omega) (by omega) (by omega)
  intro w e sig b j i h x child f d ent fa free userF _ stages fr old
  obtain ⟨_,_,_,u,bp,t,_,eq,loaded,st,pr,_,store,mt,_⟩ := stages
  have prior : Frame FsRun.TableBytes (traceWith e sig b j).cpu.external u.ram := by
    refine (forkSourceTables userF).trans ?_
    intro q hq
    obtain ⟨aw,out,ch,root⟩ := tables_stage (c := child) q hq
    rw [st.root.ram]
    refine (root_frame _ child _ q root).trans ((st.child.frame q ch).trans
      ((loaded.frame q out).trans ?_))
    rw [eq]
    exact call_frame _ _ q aw
  have empty (fd : Fin 32) :
      (ramReadU16 u.ram (Transport.fdAddr FsRun.lm child fd)).toNat = 0 := by
    have now := LoaderSpan.word32 prior _ (FsRun.TableBytes.fd child fd).byte
    have first := LoaderSpan.word32 (forkSourceTables userF) _ (FsRun.TableBytes.fd child fd).byte
    rw [FsRun.fd_low,now,← first,← FsRun.fd_low]
    exact forkChildEmpty ent fa free userF fd
  have last : Frame FsRun.TableBytes (tailRam u.ram bp i child) d.cpu.external := by
    rw [← st.done.ram]
    intro q hq
    have final := mt.mem q hq.records.input
    rw [store] at final
    exact final.trans (storeFrame i t.ram _ q (hq.call i))
  have rows := inheritedRows (ent.src.resources.tables.of_present prior pr) pr
    st.diff st.small st.bound empty bp
  exact old.transport ((surviveTables prior).trans
      ((Survive.forkTail st.diff st.small st.bound bp).trans (surviveTables last)))
    ((keptTables prior).trans (rows.trans (keptTables last)))
    (fun o _ _ _ _ => .inl (forkPosition fr o))

end Kernel.Proofs.Direct.ProcessFiles.Regular
