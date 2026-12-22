import Kernel.Proofs.EgressRunDebtFetch
import Kernel.Proofs.EgressRunStartup

namespace Kernel.Proofs.Direct.EgressRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000
openEnaInternals

variable {w : InitialWorld} {s : TraceStates} {o : TraceEvents}
  {k p id tail : Nat} {cfg : Ena.Config} {m : Ram} {f : ByteArray}
  {d : Ena.Device} {q : IoQueue}

private def FinalPending (d : Ena.Device) : TxOwed :=
  match d.ctrl.txPending with
  | [] => .idle
  | [j] => if j < 32 then .fetched ⟨d.ctrl.txCompleted,j⟩ else .invalid
  | _ => .invalid

private theorem pending_only
    (no : d.ctrl.txTail = none ∨ ∃ t u, d.ctrl.txTail = some t ∧
      d.tx = some u ∧ advance u.head t u.depth = some 0) :
    d.checkedOwedTx cfg m = FinalPending d := by
  rcases no with h | ⟨t,u,h,tx,zero⟩
  · simp only [Device.checkedOwedTx,Id.run,pure,h,FinalPending]
    rcases d.ctrl.txPending with _ | ⟨_,_ | _⟩ <;> rfl
  · simp only [Device.checkedOwedTx,Id.run,pure,h,tx,zero,FinalPending]
    rcases d.ctrl.txPending with _ | ⟨_,_ | _⟩ <;> rfl

private theorem increment (quiet : (o k).mmioWrites = []) :
    Tx.publishedCount o (k+1) = Tx.publishedCount o k := by
  rw [published_succ,Tx.txDoorbellWrites,quiet]
  rfl

variable [Kernel.Proofs.NetworkConfig]

private theorem next_fetch (a : UserDebt w s o k (s k))
    (quiet : (o k).mmioWrites = [])
    (down : Tx.nicOffline KernelLinkMap.pinned (s k) →
      Tx.nicOffline KernelLinkMap.pinned (s (k+1)))
    (hit : ((s k).nic.dev.checkedOwedTx (s k).nic.cfg (s k).cpu.external = .fetched ⟨p,id⟩ ∧
        (o k).txFrames = []) ∨
      ∃ f, (s k).nic.dev.checkedOwedTx (s k).nic.cfg (s k).cpu.external = .unfetched ⟨p,id⟩ f ∧
        (o k).txFrames = [f]) :
    ∃ j f, Timeout w s o (k+1) j p id f ∧ Tx.emittedCount o (k+1) = p+1 := by
  rcases hit with ⟨old,no⟩ | ⟨f,now,sent⟩
  · obtain ⟨j,f,r,pub,lo,hi,cmd,off,count,emit⟩ := a.fetched old
    refine ⟨j,f,⟨pub,⟨r,lo,Nat.lt_succ_of_lt hi,cmd⟩,down off,(increment quiet).trans count⟩,?_⟩
    rw [emitted_succ,no,emit]
    rfl
  · obtain ⟨j,⟨_,off,count,emit,⟨r,lo,hi,cmd⟩,_⟩,pub⟩ := a.unfetched now
    refine ⟨j,f,⟨pub,⟨r,lo,Nat.lt_succ_of_lt hi,cmd⟩,down off,(increment quiet).trans count⟩,?_⟩
    rw [emitted_succ,sent,emit]
    rfl

private theorem next_pending (a : UserDebt w s o k (s k))
    (quiet : (o k).mmioWrites = [])
    (down : Tx.nicOffline KernelLinkMap.pinned (s k) →
      Tx.nicOffline KernelLinkMap.pinned (s (k+1)))
    (update : DebtUpdate (s k).nic.cfg (s k).nic.dev (s k).cpu.external
      (s (k+1)).nic.dev (o k).txFrames)
    (no : (s (k+1)).nic.dev.ctrl.txTail = none ∨ ∃ t u,
      (s (k+1)).nic.dev.ctrl.txTail = some t ∧ (s (k+1)).nic.dev.tx = some u ∧
      advance u.head t u.depth = some 0) :
    UserDebt w s o (k+1) (s (k+1)) := by
  have final := pending_only (cfg := (s (k+1)).nic.cfg) (m := (s (k+1)).cpu.external) no
  rcases update.pending with none | ⟨n,single,count,hit⟩
  · simp only [FinalPending,none] at final
    constructor <;> simp [final]
  · obtain ⟨j,g,job,emit⟩ := next_fetch a quiet down hit
    have zero : n = 0 := job.publication.2.2.2.2.2.1
    have lt : n < 32 := by omega
    simp only [FinalPending,single,ite_eq_left lt,count] at final
    constructor
    · simp [final]
    · simp [final]
    · intro p' id' paid
      rw [final] at paid
      cases paid
      obtain ⟨r,lo,hi,cmd⟩ := job.teardown
      exact ⟨j,g,r,job.publication,lo,hi,cmd,job.offline,job.count,emit⟩
    · simp [final]

private theorem next_live (a : UserDebt w s o k (s k))
    (quiet : (o k).mmioWrites = [])
    (down : Tx.nicOffline KernelLinkMap.pinned (s k) →
      Tx.nicOffline KernelLinkMap.pinned (s (k+1)))
    (update : DebtUpdate (s k).nic.cfg (s k).nic.dev (s k).cpu.external
      (s (k+1)).nic.dev (o k).txFrames)
    (live : (s (k+1)).nic.dev.ctrl.txTail = some tail)
    (u : DmaRun.Unfetched (s k).nic.cfg (s k).nic.dev (s k).cpu.external tail q id f)
    (conf : (s (k+1)).nic.cfg = (s k).nic.cfg)
    (dma : (s k).nic.cfg.dma = c6iMetalLayout.nicDma)
    (frame : Frame DmaRun.InputByte (s k).cpu.external (s (k+1)).cpu.external) :
    UserDebt w s o (k+1) (s (k+1)) := by
  obtain ⟨j,⟨_,off,count,emit,⟨r,lo,hi,cmd⟩,sq⟩,pub⟩ := a.unfetched u.owed
  obtain ⟨v,_,_,tx,_,base,enabled,prev,_,admin,_,depth,_⟩ := sq
  have eq := Option.some.inj (tx.symm.trans u.queue)
  subst v
  obtain ⟨old,same,retain⟩ := update.tail _ live
  have ht := Option.some.inj (old.symm.trans prev)
  obtain ⟨empty,done,never,keep⟩ := retain u.empty
  have active := keep ⟨enabled,admin⟩
  obtain ⟨posted,bound,size⟩ := a.readsTx.sources _ _ _ u.owed
  have bytes : Frame (DmaRun.TxBytes q.head id f.size)
      (s k).cpu.external (s (k+1)).cpu.external := by
    apply frame.mono
    rintro _ (desc | buf)
    · exact DmaRun.descriptor_input desc
    · exact DmaRun.buffer_input bound ⟨buf.1,
        Nat.lt_of_lt_of_le buf.2 (Nat.add_le_add_left size _)⟩
  have job : Timeout w s o (k+1) j q.head id f :=
    ⟨pub,⟨r,lo,Nat.lt_succ_of_lt hi,cmd⟩,down off,(increment quiet).trans count⟩
  refine job.waiting ⟨⟨q,same.trans u.queue,rfl,base,depth,?_⟩,active.1,
    live.trans (congrArg some ht),empty,done.trans u.producer.symm,
    (posted.frame same (frame.mono fun _ hp => DmaRun.descriptor_input hp)).descriptor⟩
    (by rw [conf]; exact dma) active.2 ?_
  · rw [conf]
    exact DmaRun.read_tx u.read u.queue posted bound size bytes
  · rw [emitted_succ,never,emit]
    rfl

theorem UserDebt.next (a : UserDebt w s o k (s k))
    (quiet : (o k).mmioWrites = [])
    (down : Tx.nicOffline KernelLinkMap.pinned (s k) →
      Tx.nicOffline KernelLinkMap.pinned (s (k+1)))
    (update : DebtUpdate (s k).nic.cfg (s k).nic.dev (s k).cpu.external
      (s (k+1)).nic.dev (o k).txFrames)
    (conf : (s (k+1)).nic.cfg = (s k).nic.cfg)
    (dma : (s k).nic.cfg.dma = c6iMetalLayout.nicDma)
    (frame : Frame DmaRun.InputByte (s k).cpu.external (s (k+1)).cpu.external) :
    UserDebt w s o (k+1) (s (k+1)) := by
  cases live : (s (k+1)).nic.dev.ctrl.txTail with
  | none => exact next_pending a quiet down update (.inl live)
  | some t =>
    obtain ⟨old,tx,_⟩ := update.tail t live
    rcases DmaRun.debt_at_tail a.valid old with ⟨_,u,eq,zero⟩ | ⟨_,_,_,held⟩
    · exact next_pending a quiet down update (.inr ⟨t,u,live,tx.trans eq,zero⟩)
    · exact next_live a quiet down update live held conf dma frame

end Kernel.Proofs.Direct.EgressRun
