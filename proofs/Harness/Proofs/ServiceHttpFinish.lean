import Harness.Proofs.ServiceHttpFixed
import Harness.Proofs.ServiceHttpSetup
import Harness.Proofs.ServiceSecureFinish

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Secure (Environment Mixed Access globalEnd startedAddr MbedTlsContract NetTransportContract)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ} {i n high : Nat} {x ra : Word}
    {env : Environment σ}

def Application (a : Word) : Prop :=
  0x100166691 ≤ a.toNat ∧ a.toNat < 0x1013e7db0

structure ErasePatch (s t : X86.State σ) (high : Nat) : Prop where
  change : Binary.Change s t inBuf.toNat high
  kept : ∀ a, Application a → PhysicalMemory.read t.external a = PhysicalMemory.read s.external a

  fixed : Fixed s t

theorem ErasePatch.join (h : ErasePatch s t high) (k : ErasePatch t u high) :
    ErasePatch s u high :=
  ⟨h.change.then k.change,fun a ok => (k.kept a ok).trans (h.kept a ok),h.fixed.join k.fixed⟩

theorem Cleaned.effect (h : Cleaned s t i x n)
    (large : globalEnd + 16 ≤ (stackPtr s).toNat) (sp : (stackPtr s).toNat ≤ high)
    (lo : inBuf.toNat ≤ x.toNat) (hi : x.toNat+n ≤ high)
    (away : x.toNat+n ≤ 0x100166691 ∨ globalEnd ≤ x.toNat) :
    ErasePatch s t high := by
  obtain ⟨b,p,q⟩ := h.patch
  have below : inBuf.toNat ≤ globalEnd := by decide
  have fixed : Fixed b t := by
    rcases away with early|late
    · exact Fixed.store q (Nat.le_trans (by decide : 0x10002e078 ≤ inBuf.toNat) lo)
        (Nat.le_trans early (by decide))
    · exact Fixed.stack q late
  refine ⟨(p.expand (by omega) sp).then (q.expand lo hi),?_,
    (Fixed.stack p (by omega)).join fixed⟩
  intro a ha
  unfold Application at ha
  unfold globalEnd at *
  rw [q.other _ (by omega),p.other _ (by omega)]

structure AfterErases (s v u : X86.State σ) : Prop where
  path : CleanExit s v u
  point : Secure.Point u 0x181f 9 [pcAt 0x1b97]
  distance : (stackPtr u).toNat + 8 = (stackPtr s).toNat
  patch : ErasePatch s u ((stackPtr s).toNat + 1408)

structure CleanupReady (s : X86.State σ) : Prop where
  point : Secure.Point s 0x1b5f 10 []
  aligned : stackPtr s = stackBuf s
  header : WritableRange s (stackBuf s) 1408
  input : WritableRange s inBuf 16396
  line : WritableRange s lineBuf 8193

variable [StackModel σ] [Separate σ]

theorem erases (p : CleanupReady s) : ∃ v u, AfterErases s v u := by
  have q := p.point
  have high := q.high
  have begin_ : CleanFrame s 0x1b5f :=
    ⟨q.mapped,q.wide,q.ready,q.rip,q.bank.free.fewer (by decide),trivial⟩
  obtain ⟨a,b,v,u,ha,hb,hv,h⟩ :=
    cleanupDetailed begin_ p.aligned p.header p.input p.line
  have first : ErasePatch s a ((stackPtr s).toNat + 1408) := by
    apply ha.effect (by omega) (by omega)
    · rw [← p.aligned]
      exact Nat.le_trans (by decide : inBuf.toNat ≤ globalEnd) q.top
    · rw [← p.aligned]; exact Nat.le_refl _
    · exact Or.inr (by rw [← p.aligned]; exact q.top)
  have second : ErasePatch a b ((stackPtr s).toNat + 1408) := by
    apply hb.effect (by rw [ha.rsp]; omega) (by rw [ha.rsp]; omega) (Nat.le_refl _)
    · exact Nat.le_trans (by decide : inBuf.toNat + 16396 ≤ globalEnd) (by omega)
    · left; decide
  have third : ErasePatch b v ((stackPtr s).toNat + 1408) := by
    apply hv.effect (by rw [hb.rsp,ha.rsp]; omega) (by rw [hb.rsp,ha.rsp]; omega) (by decide)
    · exact Nat.le_trans (by decide : lineBuf.toNat + 8193 ≤ globalEnd) (by omega)
    · left; decide
  have patch := (first.join second).join third
  have before : Secure.Point v 0x1b92 10 [] :=
    ⟨⟨hv.frame.mapped,hv.frame.wide,hv.frame.ready,hv.frame.rip,
      by rw [h.rsp]; exact q.bank.free.move patch.change,trivial⟩,
      by rw [h.rsp]; exact high,q.acc.next patch.change⟩
  obtain ⟨point,_,_,distance⟩ := before.push h.finish
  rw [h.rsp] at distance
  have ch := Binary.store h.finish.mem (Nat.le_trans before.bank.room.low MemoryLayout.limit_le)
  rw [← h.finish.sp] at ch
  have large : inBuf.toNat ≤ (stackPtr u).toNat :=
    Nat.le_trans (by decide : inBuf.toNat ≤ globalEnd) point.top
  refine ⟨v,u,h,point,distance,patch.join ⟨ch.expand large (by omega),?_,Fixed.stack ch point.top⟩⟩
  intro a ha
  have away : 0x1013e7db0 ≤ (stackPtr u).toNat :=
    Nat.le_trans (by decide : 0x1013e7db0 ≤ globalEnd) point.top
  exact ch.other _ (.inl (Nat.lt_of_lt_of_le ha.2 away))

def ArenaReady (s : X86.State σ) : Prop :=
  memLoad s.external startedAddr 8 = 1 ∨ Secure.ZeroArena s.external

omit [StackModel σ] [Separate σ] in
theorem cleanupArena (patch : ErasePatch s u high) (f : Secure.Finished env u t)
    (h : ArenaReady s) : Secure.ZeroArena t.external := by
  have flag : memLoad u.external startedAddr 8 = memLoad s.external startedAddr 8 :=
    loadBefore patch.change _ _ (by decide) (by decide)
  by_cases live : memLoad u.external startedAddr 8 = 1
  · exact (f.scrub live).2.2.2
  have clean := h.resolve_left (fun started => live (flag.trans started))
  rw [f.unchanged live]
  intro j lt
  rw [patch.change.other]
  · exact clean j lt
  left
  change _ < 0x10016067c
  change j < 0x100000 at lt
  rw [bump,BitVec.toNat_add_of_lt] <;>
    simp only [show Secure.arenaAddr.toNat = 0x100060130 by rfl,BitVec.toNat_ofNat] <;> omega

structure Released (env : Environment σ) (s t : X86.State σ) : Prop where
  path : ∃ es, Mixed env s t es
  ready : ReadyToStep t
  change : Binary.Change s t Secure.dataStart ((stackPtr s).toNat + 1408)
  kept : ∀ a, Application a → PhysicalMemory.read t.external a = PhysicalMemory.read s.external a
  header : Resident t.external (stackBuf s) (List.replicate 1408 0)
  input : Resident t.external inBuf (List.replicate 16396 0)
  line : Resident t.external lineBuf (List.replicate 8193 0)
  arena : ArenaReady s → Secure.ZeroArena t.external
  scrub : memLoad s.external startedAddr 8 = 1 → Secure.Scrubbed t.external
  finish : ∃ v u f, AfterErases s v u ∧ Secure.Finished env u f ∧ Walk f t

  fixed : Fixed s t

theorem release (p : CleanupReady s) (tls : MbedTlsContract env) (net : NetTransportContract env)
    (clock : Secure.ClockSource env) :
    ∃ t, Released env s t ∧ At t 0x1b97 ∧ stackPtr t = stackPtr s ∧ Kept s t := by
  obtain ⟨v,u,w⟩ := erases p
  obtain ⟨t,f⟩ := Secure.finishDynamic w.point
    (Nat.lt_of_lt_of_le (by decide) w.point.wide) tls net clock
  obtain ⟨es,path⟩ := f.path
  have dist := w.distance
  have after : At t 0x1b97 :=
    ⟨w.point.toFrame.next f.delta.change (by decide),f.ready,w.point.wide,
      f.rip.trans w.point.bank.top⟩
  have sp : stackPtr t = stackPtr s := by
    rw [f.sp,w.path.finish.sp,pushAddr,BitVec.sub_add_cancel,w.path.rsp]
  refine ⟨t,⟨⟨es,path.prepend w.path.path⟩,f.ready,
    (w.patch.change.expand (by decide) (Nat.le_refl _)).then
      (f.delta.change.expand (Nat.le_refl _) (by omega)),?_,?_,
    f.delta.resident w.path.input (by decide) (by rw [List.length_replicate]; decide),
    f.delta.resident w.path.line (by decide) (by rw [List.length_replicate]; decide),cleanupArena w.patch f,?_,
    ⟨v,u,t,w,f,⟨0,.nil t⟩⟩,w.patch.fixed.join (.tls f.delta)⟩,
    after,sp,thenKept w.path.saved f.kept⟩
  · intro a ha
    exact (f.delta.keep a (.inl ⟨Nat.le_trans (by decide) ha.1,ha.2⟩)).trans (w.patch.kept a ha)
  · apply f.delta.change.higher w.path.header
    · rw [← p.aligned]; omega
    · rw [List.length_replicate]; exact p.header.bound
  · intro started
    apply f.scrub
    rw [loadBefore w.patch.change _ _ (by decide) (by decide)]
    exact started

theorem finishReturn (p : CleanupReady s) (tls : MbedTlsContract env)
    (net : NetTransportContract env) (clock : Secure.ClockSource env)
    (ptr : stackPtr s + 0x5a8 + 48 = stackPtr root)
    (dist : (stackPtr s).toNat + 0x5a8 = (stackPtr s + 0x5a8).toNat)
    (frame : Upper s (stackPtr s + 0x5a8) (slots root ra))
    (target : ra.toNat < memoryLimit σ) :
    ∃ u, Released env s u ∧ u.RIP = ra ∧ stackPtr u = stackPtr root + 8 ∧
      Kept root u ∧ gpr u 0 = (dword s 3).setWidth 64 := by
  obtain ⟨t,r,h,sp,keep⟩ := release p tls net clock
  have lo := p.point.bank.free.low
  obtain ⟨u,ret⟩ := epilogue (root := root) h (by rw [sp]; exact ptr)
    (by rw [sp]; omega) (by rw [sp]; exact frame.move r.change (by omega)) target
  obtain ⟨es,walk⟩ := r.path
  obtain ⟨v,b,f,e,c,w⟩ := r.finish
  refine ⟨u,⟨⟨es,walk.append ret.walk⟩,ret.ready,r.change.then (.still ret.same),?_,?_,?_,?_,?_,?_,
    ⟨v,b,f,e,c,w.join ret.walk⟩,r.fixed.join (.same ret.same)⟩,
    ret.target,ret.rsp,ret.saved,by rw [ret.result,keep.d 3 (by decide)]⟩
  all_goals rw [ret.same]
  · exact r.kept
  · exact r.header
  · exact r.input
  · exact r.line
  · exact r.arena
  · exact r.scrub

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
