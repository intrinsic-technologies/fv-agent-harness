import Harness.Proofs.HighMainWriteStage

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open _root_.Harness.Proofs.Headline.Transport (Socket)
open AppWalk (Resting)
open ServiceTrace (Stage Through Live)
open Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

theorem failureWriteTrace (inputs : WriteTrace.Inputs) : FailureWriteTrace := by
  intro r k t i root origin o s ret run visit launch send
  obtain ⟨a,ka,ai,mark⟩ := launch
  have h : WriteTrace.Position r k t i .failure s :=
    ⟨visit,a,ka,ai,mark,fun ne => (ne rfl).elim⟩
  have safe := Code.failureSafe send.pending.toStack (by have := send.high; omega)
  apply Through.bind (WriteTrace.loop inputs run h rfl send.here send.ready send.lt
    (failureArea send) safe (fun _ => send.pending.zero)
    (fun u => Code.Failure.Caller root origin o u ret)
    send.toCaller (fun caller result => caller.next result))
  rintro j _ hi _ ⟨u,next,caller,exit⟩
  exact .inr ⟨j,Nat.le_refl _,hi,.empty,u,next.visit,caller,exit.elim id id⟩

namespace WriteTrace

variable {r : KernelRun} {k t i : Nat} {p : Code.Port} {s root : Slot.CPU}
    {z : Socket} {key : Option Bytes} {turn : Main.Loop} {batch : Bytes}

private theorem normal (inputs : Inputs) (cleanup : ServiceTrace.Cleanup)
    (run : ServiceTrace.Run r k t) (live : Live r k t i s)
    (rest : Resting r k z s) (buf : WriteBuffer root s key turn batch)
    (port : p = .replyHead ∨ p = .replyData) (here : At s p.top) (ready : p.ready s)
    (lt : p.used s < (p.limit s).toNat) (area : Slot.Area (p.base s) (p.limit s).toNat)
    (safe : p.Safe s) :
    Stage r k t i fun l => ∃ u, Live r k t l u ∧ Resting r k z u ∧
      WriteBuffer root u key turn batch ∧ At u p.done := by
  have wr : p.fd = 1 := by rcases port with rfl | rfl <;> rfl
  have normal : p ≠ .failure := by rcases port with rfl | rfl <;> intro eq <;> cases eq
  let I := fun u => Resting r k z u ∧ WriteBuffer root u key turn batch
  have keep : ∀ {v a b u bs}, I v → Code.Port.Result (physicalEnv r k t) p v a b u bs → I u := by
    intro v a b u bs inv result
    obtain ⟨out,stable⟩ := inv.2.next port result
    exact ⟨stable.rest inv.1,out⟩
  apply Through.bind (loop inputs run (Position.ofLive live) wr here ready lt area safe
    (fun eq => (normal eq).elim) I ⟨rest,buf⟩ keep)
  rintro j _ hi _ ⟨u,next,⟨idle,out⟩,exit⟩
  have last := next.live normal
  rcases exit with abort | done
  · have stop : At u 0x4bd3 := by rcases port with rfl | rfl <;> exact abort
    obtain ⟨a,ka,aj,mark,_⟩ := last.launch
    exact ServiceTrace.Terminal.finish (cleanup run next.visit ⟨a,ka,aj,mark⟩
      (out.output.ctx.cleanup (n := 1) stop out.output.status))
  exact .inr ⟨j,Nat.le_refl _,hi,.empty,u,last,idle,out,done⟩

end WriteTrace

theorem replyWriteTrace (inputs : WriteTrace.Inputs) (setup : ProtectedWriteSetup)
    (cleanup : ServiceTrace.Cleanup) : ReplyWriteTrace := by
  intro r k t i z root s loop batch run live rest output here ptr size lim data nonempty
  have buf : WriteBuffer root s (Main.bootKey r k) loop batch := ⟨output,ptr,size,data⟩
  obtain ⟨v,walk,stable,header,top,zero,_⟩ := setup.header buf here lim
  apply ServiceTrace.regularBind (inputs.walk run.horizon run.view run.forms walk
    live.lo live.hi live.here (fun dest => TlsEntrySp.Observation.offset dest top.ip))
  intro j ij jt steps site
  have first := live.transport ij jt steps site (stable.scratch live.scratch)
  apply Through.bind (WriteTrace.normal inputs cleanup run first (stable.rest rest) header
    (p := .replyHead) (.inl rfl) top True.intro (by rw [zero]; change 0 < 5; decide)
    header.headerArea header.output.ctx.base.writeSafe)
  rintro l _ _ _ ⟨w,filled,idle,ready,atBody⟩
  obtain ⟨x,path,body,start⟩ := setup.body ready atBody
  apply ServiceTrace.regularBind (inputs.walk run.horizon run.view run.forms path.safe
    filled.lo filled.hi filled.here (fun dest => TlsEntrySp.Observation.offset dest path.ip))
  intro m lm mt middle reached
  have same : Stable w x := Stable.ofMem path.mem
  have second := filled.transport lm mt middle reached (same.scratch filled.scratch)
  have positive : Code.Port.replyData.used x < (Code.Port.replyData.limit x).toNat := by
    rw [start]
    change 0 < (dword x 9).toNat
    rw [body.size]
    exact List.length_pos_iff.mpr nonempty
  have safe := Code.batchSafe body.ptr (by rw [body.size]; exact lim)
  apply Through.bind (WriteTrace.normal inputs cleanup run second (same.rest idle) body
    (p := .replyData) (.inr rfl) path.toAt body.output.cap positive (body.bodyArea lim) safe)
  rintro n _ hi _ ⟨u,back,final,result,done⟩
  exact .inr ⟨n,Nat.le_refl _,hi,.empty,u,back,final,result.output,done⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
