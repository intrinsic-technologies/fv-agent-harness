import Harness.Proofs.ServiceSecureGuards
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Secure
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ} {env : Environment σ}
    {i j k n : Nat} {vs : List Word} {v a : Word} {c : Region}

variable [Separate σ]
variable [StackModel σ] (tls : MbedTlsContract env) (net : NetTransportContract env)

def Scrubbed (m : σ) : Prop :=
  PhysicalMemory.read m verifiedAddr = some 0 ∧
  PhysicalMemory.read m connectedAddr = some 0 ∧
  PhysicalMemory.read m startedAddr = some 0 ∧ ZeroArena m

include tls net

theorem optionalClose (p : Point s 0x186a (n+1) vs) :
    ∃ t, Point t 0x1878 (n+1) vs ∧ Stable env s t := by
  obtain ⟨a,pa,ha,_⟩ := connectedTest (env := env) p
  split at pa
  · exact ⟨a,pa,ha⟩
  obtain ⟨t,pt,ht⟩ := disconnect tls net pa
  exact ⟨t,pt,ha.join ht⟩

theorem cleanupBody (p : Point s 0x1863 (n+1) vs) :
    ∃ t, Point t 0x18c5 (n+1) vs ∧ Span env s t ∧ Scrubbed t.external ∧
      ∀ j ∈ preserved, j ≠ 3 → gpr t j = gpr s j := by
  obtain ⟨a,pa,ha,ga,va,_⟩ := clearVerified (env := env) p
  obtain ⟨b,pb,hb⟩ := optionalClose tls net pa
  obtain ⟨c,pc,gc⟩ := pb.here.start.edit (op := op1878 pb.wide) 0x187a 3
    ((dword b 3 ^^^ dword b 3).setWidth 64) (pinned1878 pb.wide) pb.rip rfl rfl
  have sp : stackPtr c = stackPtr b := by change gpr c 4 = gpr b 4; rw [gc]; rfl
  have q := pb.after (.same pc.mem) pc.ready pc.ip sp
  have hc : Span env b c := ⟨⟨[],.walk pc.walk⟩,sp,.same pc.mem⟩
  have zero : gpr c 3 = 0 := by rw [gc,BitVec.xor_self]; rfl
  obtain ⟨d,pd,hd,gd,cd,md⟩ := clearConnected (env := env) q zero
  obtain ⟨e,pe,he,arena⟩ := freeAll tls net pd
  have zero' : gpr e 3 = 0 := by rw [he.kept 3 (by decide),gd,zero]
  obtain ⟨t,pt,ht,gt,st,mt⟩ := clearStarted (env := env) pe zero'
  refine ⟨t,pt,ha.join (hb.toSpan.join (hc.join (hd.join (he.toSpan.join ht)))),
    ⟨?_,?_,st,?_⟩,?_⟩
  · rw [mt.other _ (by decide),he.flags _ (.inl rfl),md.other _ (by decide),pc.mem,
      hb.flags _ (.inl rfl),va]
  · rw [mt.other _ (by decide),he.flags _ (.inr (.inl rfl)),cd]
  · intro i hi
    rw [mt.other _ (.inr ?_)]
    · exact arena i hi
    · change 0x10006012c + 1 ≤ (bump arenaAddr i).toNat
      change i < 0x100000 at hi
      rw [bump,BitVec.toNat_add_of_lt] <;>
        simp only [show arenaAddr.toNat = 0x100060130 by rfl,BitVec.toNat_ofNat] <;> omega
  · intro j hj ne
    rw [gt,he.kept j hj,gd,gc,setReg,ite_eq_right ne,hb.kept j hj,ga]

end JobChannel.HTTPS.Agent.ServiceElf.Secure
