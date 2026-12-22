import Harness.Proofs.ProcessTransportPollStableWalk
import Harness.Proofs.ProcessTransportPollProtectedOptionMss
import Harness.Proofs.ProcessTransportPollProtectedMss
import Harness.Proofs.ProcessTransportPollStage

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Global

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] [Separate σ] [StackModel σ] {s t u : X86.State σ}

structure Parsed (s t : X86.State σ) (i : Nat) : Prop extends At t i where
  walk : PollWalk 0x100060130 s t
  keep : Keep s t [0,1,2]
  delta : Binary.Change s t peer_mss.toNat (peer_mss.toNat+2)

omit [Separate σ] [StackModel σ] in
theorem Parsed.join {i j : Nat} (a : Parsed s t i) (b : Parsed t u j) : Parsed s u j :=
  ⟨b.toAt,a.walk.join b.walk,fun r free => (b.keep r free).trans (a.keep r free),
    a.delta.then b.delta⟩

omit [Separate σ] [StackModel σ] in
theorem OptionPath.parsed {i : Nat} (p : OptionPath s t i) : Parsed s t i :=
  ⟨p.toAt,p.walk,fun r free => p.keep r (by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    simpa using free.2.1),p.delta⟩

omit [Separate σ] [StackModel σ] in
theorem Parsed.forget {i : Nat} (p : Parsed s t i) : Poll.Parsed s t i :=
  ⟨p.toAt,CleanProtectedWalk.forgetWalk p.walk.walk,p.keep,p.delta⟩

theorem scanLoop (p : At s 0x904) (access : GlobalAccess s) (h : Scan s) :
    ∃ t, Parsed s t 0x951 := by
  suffices go : ∀ fuel, ∀ {s : X86.State σ}, At s 0x904 → GlobalAccess s → Scan s →
      (gpr s 13).toNat ≤ (gpr s 0).toNat + fuel → ∃ t, Parsed s t 0x951 from
    go (gpr s 13).toNat p access h (by omega)
  intro fuel
  induction fuel with
  | zero =>
    intro s _ _ hs left
    have := hs.fits
    omega
  | succ fuel ih =>
    intro s ps a hs left
    obtain ⟨v,step⟩ := scanOption ps a hs
    rcases step with stop | ⟨pv,sz⟩
    · exact ⟨v,stop.parsed⟩
    obtain ⟨w,route,keep⟩ := advanceScan pv.toAt (hs.keep pv.keep) sz
    have path : ∀ {i}, StablePath 0 v w i → Parsed s w i := by
      intro i q
      refine pv.parsed.join ⟨q.toAt,q.pollNet,?_,.still q.mem⟩
      intro r free
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
      exact keep r (by
        simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
        exact ⟨free.1,free.2.2⟩)
    rcases route with done | ⟨pw,hw,inc⟩
    · exact ⟨w,path done⟩
    have through := path pw
    have rest : (gpr w 13).toNat ≤ (gpr w 0).toNat + fuel := by
      rw [through.keep 13 (by decide)]
      rw [pv.keep 0 (by decide)] at inc
      omega
    obtain ⟨t,tail⟩ := ih pw.toAt (a.keep through.delta) hw rest
    exact ⟨t,through.join tail⟩

theorem scan (p : At s 0x8f9) (access : GlobalAccess s) (packet : PacketAt s) :
    ∃ t, Parsed s t 0x951 := by
  obtain ⟨a,route,ka⟩ := startScan p packet
  have path : ∀ {i}, StablePath 0 s a i → Parsed s a i := by
    intro i pa
    refine ⟨pa.toAt,pa.pollNet,?_,.still pa.mem⟩
    intro r free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    exact ka r (by simpa using free.1)
  rcases route with done | ⟨pa,ha⟩
  · exact ⟨a,path done⟩
  obtain ⟨t,tail⟩ := scanLoop pa.toAt (access.same pa.mem) ha
  exact ⟨t,(path pa).join tail⟩

theorem options (p : At s 0x8f9) (access : GlobalAccess s) (packet : PacketAt s) :
    ∃ t, Parsed s t 0xb9a ∨ Parsed s t 0x974 ∧
      0 < (memLoad t.external peer_mss 16).toNat ∧
      (memLoad t.external peer_mss 16).toNat ≤ 1460 := by
  obtain ⟨a,pa⟩ := scan p access packet
  obtain ⟨t,pt,cert,keep,delta,clamp⟩ := pollMss pa.toAt (access.keep pa.delta)
  have path : ∀ {i}, At t i → Parsed s t i := by
    intro i atT
    refine pa.join ⟨atT,cert,?_,delta⟩
    intro r free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    exact keep r (by simpa using free.1)
  split at pt
  · exact ⟨t,.inl (path pt)⟩
  · exact ⟨t,.inr ⟨path pt,by omega,by omega⟩⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace
