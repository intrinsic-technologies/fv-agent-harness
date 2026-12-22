import Harness.Proofs.ProcessCorePorts

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ProcessCore
open X86.Machine X86Proofs Harness.Spec.Runtime
open JobChannel.Startup JobChannel.Controller JobChannel.Controller.Dispatch
open JobChannel.Gate JobChannel.CoreTransfer JobChannel.Controller.Writing
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Controller.Parsing
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open scoped JobChannel.Controller.Slot2
open Core (CPU)

variable {P : Prop} {r : KernelRun} {k n off ret count turn idx pos seen : Nat} {ed : Edition}
  {s a caller origin : CPU} {q : Ports} {x : BitVec 64} {data : Bytes} {call : Harness.Call}

theorem Missing.putCommand (h : Missing r k n P s q) (run : Replay r k n ed P)
    (offer : Offer (Built.image ed) s caller a off ret .command x data)
    (fail : ∀ {w : CPU}, Resumed (Built.image ed) caller w ret 2 →
      ∃ u, Exit (Built.image ed) w u 2)
    (range : 0x100002000 ≤ x.toNat ∧ x.toNat + data.length ≤ 0x100348000)
    (dead : Compiled.incoming (pcAt ret) = 0 := by kernel_rfl) :
    ∃ w q', Resumed (Built.image ed) caller w ret 0 ∧ Missing r k n P w q' := by
  obtain ⟨rs,w,unused,c,e,more⟩ := h.command run offer.route offer.inv offer.atCall.depth range dead
  obtain ⟨_,_,session,_⟩ := offer.account e h.1.command.ready
  have fin := (offer.inv.admits session).endState
  cases status : (Harness.transfer data (rs.map Signal.outcome)).status <;> rw [status] at fin
  · exact ⟨w,_,offer.afterWrite session fin.2,more⟩
  · obtain ⟨_,exit⟩ := fail (offer.afterWrite session fin.2)
    exact (more.endAt run exit).elim
  · exact Bool.noConfusion (show true = false from fin.1)

theorem Missing.issue (h : Missing r k n P s q) (run : Replay r k n ed P)
    (p : At (Built.image ed) s 0x2c0 driveSP) (f : Program (Built.image ed) ed)
    (old : Saved s origin) (index : Index s count turn idx) (row : Entry s idx pos seen (.call call)) :
    ∃ t q', ReadStart (Built.image ed) s t count turn idx ∧ Missing r k n P t q' := by
  obtain ⟨u,a,offer,qu,selected⟩ := firstOffer p f index row
  obtain ⟨w,qa,resumed,first⟩ := h.putCommand run offer
    (fun ret => failedHeader ret.point f ((offer.memory.join ret.scratch).saved old) ret.rc)
    (by change _ ∧ headerAddr.toNat + 5 ≤ _; decide)
  obtain ⟨v,b,args,qv,field⟩ := argumentOffer resumed.point f (resumed.index qu)
    (resumed.command selected) resumed.rc
  have delta := (offer.memory.join resumed.scratch).join args.memory
  have range : InData (argPtr pos call) call.args.length := InData.reply field.bound
  obtain ⟨w',qb,back,second⟩ := first.putCommand run args
    (fun ret => failedArguments ret.point f.toDriver ((delta.join ret.scratch).saved old) ret.rc)
    ⟨range.above,Nat.le_trans range.high (by decide)⟩
  obtain ⟨t,go,start⟩ := afterArguments back.point f.toDriver (back.index qv)
    (back.command field).size (delta.join back.scratch) back.rc
  exact ⟨t,qb,start,second.travel run go⟩

end JobChannel.HTTPS.Agent.ProcessCore
