import Harness.Proofs.ProcessTransportAppEntryDefaults
import Harness.Proofs.ProcessTransportAppEntryRoots
import Harness.Proofs.ProcessTransportAppEntryAuth
import Harness.Proofs.ProcessTransportAppEntryBio

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry.Config
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

open Secure.Setup (Iteration anchorOp anchorAt anchorPtr anchorSize)

variable {s : Slot.CPU} {first : Bool}

theorem afterInit (tls : Rules) (p : Setup.State s 0x13f8) :
    Run tls s 0x1519 [.crypto,.defaults,.r1,.r4,.auth,.chain,.rng,.protocols,
      .setup,.hostname,.bio] := by
  have d := doCrypto tls p
  have e := d.bind (fun _ q _ => doDefaults tls q)
  have f := e.bind (fun _ q _ => bothRoots tls q)
  have g := f.bind (more := [.auth]) (j := 0x1489) (next := fun t => gpr t 15 = configAddr)
    (fun _ q _ => by
      obtain ⟨t,pt,h,cfg,v⟩ := versions q
      exact (doAuth tls pt cfg v).prepend h)
  have h := g.bind (fun _ q cfg => doChain tls q cfg)
  have i := h.bind (fun _ q cfg => doRng tls q cfg)
  have j := i.bind (fun _ q cfg => doProtocols tls q cfg)
  have k := j.bind (fun _ q _ => doSetup tls q)
  have l := k.bind (fun _ q _ => doHostname tls q)
  exact l.bind (fun _ q _ => doBio tls q)

theorem configure (tls : Rules) (p : Setup.State s 0x13c3) :
    Run tls s 0x1519 Setup.localOrder := by
  have beginSetup := (doArena tls p).bind (fun _ q _ => runInitializers tls q)
  exact beginSetup.bind (fun _ q _ => afterInit tls q)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry.Config
