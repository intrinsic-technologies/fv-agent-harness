import Harness.Proofs.ServiceSecureContract

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Secure
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Launch.Machine (Frame pushFrameStep)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ} {env : Environment σ}
    {i j k n : Nat} {vs : List Word} {v a : Word} {c : Region}

structure Access (s : X86.State σ) : Prop where
  start : DataReadable s startedAddr 1
  verified : DataReadable s verifiedAddr 1
  connected : DataReadable s connectedAddr 1
  deadline : DataReadable s deadlineAddr 8
  finishBy : DataReadable s finishByAddr 8
  writeStarted : DataWritable s startedAddr 1
  writeVerified : DataWritable s verifiedAddr 1
  writeConnected : DataWritable s connectedAddr 1

theorem Access.next (acc : Access s) (ch : Binary.Change s t i j) : Access t :=
  ⟨ch.read acc.start,ch.read acc.verified,ch.read acc.connected,ch.read acc.deadline,
    ch.read acc.finishBy,ch.write acc.writeStarted,ch.write acc.writeVerified,
    ch.write acc.writeConnected⟩

structure Point (s : X86.State σ) (i n : Nat) (vs : List Word) : Prop
    extends Frame s i n vs where
  high : globalEnd + 8*n ≤ (stackPtr s).toNat
  acc : Access s

theorem Point.top (p : Point s i n vs) : globalEnd ≤ (stackPtr s).toNat := by
  have := p.high
  omega

def SameFlags (s t : X86.State σ) :=
  ∀ a, Flag a → PhysicalMemory.read t.external a = PhysicalMemory.read s.external a

omit [Bindings] trans event [MemoryModel σ] [DataModel σ] in
theorem SameFlags.then (h : SameFlags s t) (k : SameFlags t u) : SameFlags s u :=
  fun a ok => (k a ok).trans (h a ok)

omit [Bindings] trans event [MemoryModel σ] [DataModel σ] in
theorem flags_same (m : t.external = s.external) : SameFlags s t :=
  fun _ _ => by rw [m]

theorem flags_stack (d : Binary.Change s t i j) (lo : globalEnd ≤ i) : SameFlags s t := by
  intro a ok
  have lt : a.toNat < globalEnd := by rcases ok with rfl|rfl|rfl <;> decide
  exact d.other _ (.inl (Nat.lt_of_lt_of_le lt lo))

structure Span (env : Environment σ) (s t : X86.State σ) : Prop where
  path : ∃ es, Mixed env s t es
  sp : stackPtr t = stackPtr s
  delta : Delta s t (stackPtr s).toNat

structure Stable (env : Environment σ) (s t : X86.State σ) : Prop extends Span env s t where
  kept : Kept s t
  flags : SameFlags s t

theorem Span.join (h : Span env s t) (k : Span env t u) : Span env s u := by
  obtain ⟨_,first⟩ := h.path
  obtain ⟨_,last⟩ := k.path
  exact ⟨⟨_,first.join last⟩,k.sp.trans h.sp,h.delta.join (h.sp ▸ k.delta)⟩

theorem Stable.join (h : Stable env s t) (k : Stable env t u) : Stable env s u :=
  ⟨h.toSpan.join k.toSpan,thenKept h.kept k.kept,h.flags.then k.flags⟩

variable [Separate σ]

theorem Point.after (p : Point s i n vs) (d : Delta s t (stackPtr s).toNat)
    (r : ReadyToStep t) (ip : t.RIP = pcAt j) (sp : stackPtr t = stackPtr s) :
    Point t j n vs :=
  ⟨⟨p.toFrame.next d.change (by decide),p.wide,r,ip,p.bank.next sp d.change (Nat.le_refl _)⟩,
    by rw [sp]; exact p.high,p.acc.next d.change⟩

theorem Point.push (p : Point s i (n+1) vs) (call : Pushed s t j v) :
    Point t j n (v::vs) ∧ Delta s t (stackPtr s).toNat ∧ SameFlags s t ∧
    (stackPtr t).toNat+8 = (stackPtr s).toNat := by
  obtain ⟨q,d⟩ := pushFrameStep p.toFrame call.step call.ready call.rip call.keep call.sp
    call.slot call.mem
  have dist : (stackPtr t).toNat+8 = (stackPtr s).toNat := d.rsp
  have lo := p.high
  have high : globalEnd + 8*n ≤ (stackPtr t).toNat := by omega
  have m := Binary.store call.mem (Nat.le_trans p.bank.room.low MemoryLayout.limit_le)
  rw [← call.sp] at m
  have above : globalEnd ≤ (stackPtr t).toNat := by omega
  exact ⟨⟨q,high,p.acc.next m⟩,Delta.stack m above (by change (stackPtr t).toNat+8 ≤ _; omega),
    flags_stack m above,dist⟩

theorem Point.clear (p : Point s i n vs) (st : PutByte s t j a 0) (f : Flag a) :
    Point t j n vs ∧ Span env s t ∧ gpr t = gpr s ∧ PhysicalMemory.read t.external a = some 0 := by
  have delta := Delta.flag st.change f p.top
  have sp : stackPtr t = stackPtr s := congrFun st.regs 4
  exact ⟨p.after delta st.ready st.rip sp,⟨⟨[],.walk (walk_one st.next)⟩,sp,delta⟩,st.regs,st.read⟩

theorem invoke {f : Foreign} (p : Point s i (n+1) vs)
    (call : Pushed s t f.pc (pcAt j)) (limit : (pcAt j).toNat < 0x100100000)
    (tls : MbedTlsContract env) (net : NetTransportContract env)
    (args : CleanupArgs f t) :
    ∃ u, Point u j (n+1) vs ∧ Stable env s u ∧
      (f = .mbedtls_platform_zeroize → ZeroArena u.external) := by
  obtain ⟨q,d,w,dist⟩ := p.push call
  have ent : Entry t f := ⟨q.ready,q.rip,q.bank.used.1,by
    rw [q.bank.top]; exact Nat.lt_of_lt_of_le limit p.wide,q.top⟩
  have run : ∃ u, ForeignReturn env f t u ∧
      (f = .mbedtls_platform_zeroize → ZeroArena u.external) := by
    cases transport : f.transport with
    | false => exact tls.cleanup f t transport ent args
    | true =>
      have eq : f = .net_close := by
        cases f <;> simp [Foreign.transport,CleanupArgs] at transport args ⊢
      subst f
      obtain ⟨u,ok⟩ := net.close t ent
      exact ⟨u,ok,fun bad => by contradiction⟩
  obtain ⟨u,r,zero⟩ := run
  have delta := d.join (r.delta.widen (by omega))
  have sp : stackPtr u = stackPtr s := by
    rw [r.sp,call.sp,pushAddr,BitVec.sub_add_cancel]
  refine ⟨u,p.after delta r.ready (r.rip.trans q.bank.top) sp,
    ⟨⟨⟨_,Mixed.prepend (walk_one call.step) (.external q.rip r.event)⟩,sp,delta⟩,
      thenKept (singleKept call.keep) r.kept,w.then r.flags⟩,zero⟩

end JobChannel.HTTPS.Agent.ServiceElf.Secure
