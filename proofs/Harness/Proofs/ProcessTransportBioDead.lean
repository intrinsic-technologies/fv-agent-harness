import Harness.Proofs.ProcessTransportBioFinish
import Harness.Proofs.ProcessTransportBioLoop
import Harness.Proofs.ProcessTransportBioStack
import Harness.Proofs.ProcessTransportCursorQueue

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {s a b x y t : X86.State σ} {env : Environment σ}
    {n : Nat} {vs : List Word} {ra : Word} {reading : Clock.Reading}

structure Stopped (s t : X86.State σ) : Prop where
  ready : ReadyToStep t
  rip : t.RIP = stackTop s
  sp : stackPtr t = stackPtr s + 8
  kept : Kept s t
  delta : Binary.Change s t ((stackPtr s).toNat-72) (stackPtr s).toNat
  dead : memLoad t.external Global.state 32 = 4
  status : gpr t 0 = 0xffff9800 ∨ gpr t 0 = 0xffff9400

theorem keepDead (p : Fr s 0x1630 (n+9) [ra])
    (ch : Binary.Change s t ((stackPtr s).toNat-72) (stackPtr s).toNat)
    (dead : memLoad s.external Global.state 32 = 4) :
    memLoad t.external Global.state 32 = 4 := by
  have space := stackBound p
  have bound : Global.state.toNat+4 ≤ Binary.floor := by decide
  exact (loadAcross (x := Global.state) (bits := 32) ch (by decide)
    (.inl (by change Global.state.toNat+4 ≤ _; omega))).trans dead

variable [StackModel σ]

theorem xdead (p : Fr s 0xc22 n (pcAt 0x166c :: vs)) (m : GlobalAccess s)
    (dead : memLoad s.external Global.state 32 = 4) :
    ∃ t, CertWalk s t ∧ Binary.Returned s t dataStart ∧ t.external = s.external ∧
      gpr t 0 = 0xffffffffffffffff := by
  have state : StateAt s .online := .inr (.inr dead)
  obtain ⟨a,pa,ka,ax⟩ := stateGuard (atFrame p) m state
  rw [ite_eq_left dead] at pa
  have sp : stackPtr a = stackPtr s := ka 4 (by decide)
  obtain ⟨t,pt,w,st,mem,kt⟩ := xret (afterFrame p pa sp)
    (Nat.lt_of_lt_of_le (by decide) p.wide) (by decide)
  have same := mem.trans pa.mem
  refine ⟨t,pa.walk.join w,⟨pt.ready,pt.rip.trans p.bank.top.symm,
    by rw [st,sp],?_,.still same⟩,same,(kt 0 (by decide)).trans ax⟩
  have free : ∀ r ∈ preserved, r ∉ ([4] : List Reg) ∧ r ∉ ([0,1] : List Reg) := by decide
  exact fun r ok => (kt r (free r ok).1).trans (ka r (free r ok).2)

theorem Asking.dead [Separate σ] (request : Asking s a b x n ra)
    (p : Fr s 0x1630 (n+9) [ra]) (m : GlobalAccess s)
    (limit : ra.toNat < memoryLimit σ) (safe : SafeReturn ra)
    (edge : env.syscall x y) (resp : Clock.Response x y reading)
    (dead : memLoad s.external Global.state 32 = 4) :
    ∃ t, CertWalk y t ∧ Stopped s t := by
  obtain ⟨c,w,timeout|dispatch⟩ := request.gate p limit safe m edge resp
  · exact ⟨c,w,timeout.ready,timeout.rip,timeout.sp,timeout.kept,timeout.delta,
      keepDead p timeout.delta dead,.inl timeout.status⟩
  obtain ⟨d,wd,out,mem,res⟩ := xdead dispatch.point (m.keep dispatch.delta)
    (keepDead p dispatch.delta dead)
  obtain ⟨t,wt,r,e,ans⟩ := dispatch.finish p (by omega) limit safe out
  have change := dispatch.delta.then (Binary.Change.still (e.trans mem))
  exact ⟨t,w.join (wd.join wt),r.ready,r.rip,r.rsp,r.saved,change,keepDead p change dead,
    .inr (by rw [ans,res,answer_rejected])⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
