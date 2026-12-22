import Harness.Proofs.ServiceHttpResult
import Harness.Proofs.ServiceHttpGetLine
import Harness.Proofs.ServiceSecureArena

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Secure (Environment Mixed Disclosure MbedTlsContract NetTransportContract
  Point Delta Started globalEnd dataStart)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ} {ra : Word}
    {i n hi : Nat} {key body raw : Bytes} {env : Environment σ}
    {d : Disclosure σ} {ok began first last : Bool} {es : List (Secure.Event σ)}
    {blocks : List Bytes}

structure PostPolicy (env : Environment σ) (d : Disclosure σ) : Prop where
  cleanup : MbedTlsContract env
  close : NetTransportContract env
  send : MbedTlsContract.Write env
  read : MbedTlsContract.Read env
  writes : MbedTlsContract.DisclosureBound env d
  silent : Silent env d
  clock : ∃ v, Clock.Contract env v

structure PostPolicyDynamic (env : Environment σ) (d : Disclosure σ) : Prop where
  cleanup : MbedTlsContract env
  close : NetTransportContract env
  send : MbedTlsContract.Write env
  read : MbedTlsContract.Read env
  writes : MbedTlsContract.DisclosureBound env d
  silent : Silent env d
  clock : Secure.ClockSource env

theorem PostPolicy.dynamic (h : PostPolicy env d) : PostPolicyDynamic env d :=
  ⟨h.cleanup,h.close,h.send,h.read,h.writes,h.silent,.fixed h.clock⟩

structure SentPath (env : Environment σ) (d : Disclosure σ) (s t : X86.State σ)
    (key body : Bytes) (ok began first last : Bool) : Prop where
  delta : PostDelta s t (stackPtr s).toNat
  arena : Secure.ZeroArena s.external → ArenaReady t
  started : ok = true → memLoad t.external Secure.startedAddr 8 = 1
  trace : ∃ init turn sends xs a b,
    Observed env d s t (init ++ turn ++ sends) xs ∧ xs <+: header key body.length ++ body ∧
    init ≠ [] ∧ NoWrites init ∧ NoWrites turn ∧
    (ok = true → Secure.VerifiedTrace a b init) ∧
    (if ok && began then Requests key body sends first last
     else sends = [] ∧ first = false ∧ last = false)

theorem SentPath.release {v : X86.State σ}
    (p : SentPath env d root s key body ok began first last)
    (silent : Silent env d)
    (reads : Mixed (restricted env false) s t es) (trace : Reads es blocks)
    (skip : last = false → es = [] ∧ blocks = [])
    (before : Binary.Change s t dataStart (stackPtr root).toNat)
    (fixed : Fixed s t) (clean : Secure.ZeroArena root.external → ArenaReady t)
    (keep : ∀ a : Word, afterLine ≤ a.toNat → a.toNat < rawPtr.toNat →
      PhysicalMemory.read t.external a = PhysicalMemory.read s.external a)
    (provenance : RawResult s t blocks) (rawData : Resident t.external rawPtr raw)
    (output : raw = Http.post key body ⟨ok,began,first,last,blocks⟩)
    (r : PostReturn (restricted env false) root t v ra (BitVec.ofNat 32 raw.length)) :
    PostResult env d root v ra key body raw := by
  obtain ⟨init,turn,sends,xs,a,b,h,pre,active,ni,nt,auth,req⟩ := p.trace
  obtain ⟨finish,path⟩ := r.path
  obtain ⟨start,_,_,rel,_⟩ := r.finish
  have donePath := (h.after (.silent reads silent)).after (.silent path silent)
  have bound : raw.length ≤ bodyMax := by rw [output]; exact post_bound _ _ _
  have small : raw.length < 2^32 := Nat.lt_of_le_of_lt bound (by decide)
  unfold bodyMax at bound
  have src : RawResult root v blocks := provenance.around
    (.fromKeep fun x lo top => p.delta.keep x (Nat.le_trans (by decide) lo) top)
    (.fromKeep fun x lo top => r.keep x ⟨Nat.le_trans (by decide) lo,top⟩)
  have witness : PostWitness env d root v key body raw _ ⟨ok,began,first,last,blocks⟩ :=
    ⟨donePath.path,by simp [active],donePath.clocks,
    donePath.elsewhere,by rw [donePath.authenticated]; exact pre,donePath.gated,output,
    ⟨a,b,init,turn,sends,es,finish,rfl,active,ni,nt,(original path).2.2 rfl,auth,req,trace,skip⟩,src⟩
  refine ⟨⟨_,_,witness⟩,
    r.ready,r.rip,r.sp,r.saved,?_,?_,(p.delta.change.then before).then r.change,
    (p.delta.fixed.join fixed).join r.fixed,?_,r.erased,r.input,r.line,⟨start,rel.finish⟩,fun z => r.arena (clean z),?_⟩
  · rw [r.result]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  · intro j lt
    have addr : (bump rawPtr j).toNat = 0x100fe7db0 + j := by
      rw [bump,BitVec.toNat_add_of_lt] <;>
        simp only [show rawPtr.toNat = 0x100fe7db0 by rfl,BitVec.toNat_ofNat] <;> omega
    rw [r.keep _ (by unfold Application; omega)]
    exact rawData j lt
  · intro x lo high
    rw [r.keep x ⟨lo,Nat.lt_trans high (by decide)⟩,keep x lo high]
    exact p.delta.keep _ (Nat.le_trans (by decide) lo) (Nat.lt_trans high (by decide))

  · obtain ⟨written,store,sub⟩ := src
    exact ⟨_,_,written,witness,store,sub⟩

theorem SentPath.failure (p : SentPath env d root s key body ok began first false)
    (silent : Silent env d)
    (r : PostReturn (restricted env false) root s t ra 0) :
    PostResult env d root t ra key body [] :=
  p.release silent (.walk ⟨0,.nil _⟩) .nil (fun _ => ⟨rfl,rfl⟩) (.still rfl)
    (.same rfl) p.arena (fun _ _ _ => rfl) ⟨[],.empty (fun _ _ => rfl),.slnil⟩ (by intro i lt; simp at lt) (by simp [Http.post]) r

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
