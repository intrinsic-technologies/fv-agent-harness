import Harness.Proofs.ServiceHttpObserved
import Harness.Proofs.ServiceHttpRaw

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Secure (Environment Mixed Disclosure externalBytes dataStart StartAccess)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {key body raw : Bytes} {ra : Word}
    {env : Environment σ} {d : Disclosure σ} {es : List (Secure.Event σ)}
    {o : Outcomes} {hi : Nat}

def Stages (key body : Bytes) (o : Outcomes) (es : List (Secure.Event σ)) : Prop :=
  ∃ a b init turn sends reads finish,
    es = init ++ turn ++ sends ++ reads ++ finish ∧
    init ≠ [] ∧ NoWrites init ∧ NoWrites turn ∧ NoWrites finish ∧
    (o.started = true → Secure.VerifiedTrace a b init) ∧
    (if o.started && o.began then Requests key body sends o.sentHeader o.sentBody
     else sends = [] ∧ o.sentHeader = false ∧ o.sentBody = false) ∧
    Reads reads o.blocks ∧ (o.sentBody = false → reads = [] ∧ o.blocks = [])

structure PostWitness (env : Environment σ) (d : Disclosure σ)
    (s t : X86.State σ) (key body raw : Bytes) (es : List (Secure.Event σ))
    (o : Outcomes) : Prop where
  path : Mixed env s t es
  active : es ≠ []
  clocks : Clocks es
  elsewhere : externalBytes d.elsewhere es = []
  authenticated : externalBytes d.authenticated es <+: header key body.length ++ body
  gated : Gated es
  output : raw = Http.post key body o
  stages : Stages key body o es
  provenance : RawResult s t o.blocks

structure PostResult (env : Environment σ) (d : Disclosure σ) (s t : X86.State σ)
    (ra : Word) (key body raw : Bytes) : Prop where
  trace : ∃ es o, PostWitness env d s t key body raw es o
  ready : ReadyToStep t
  rip : t.RIP = ra
  sp : stackPtr t = stackPtr s + 8
  kept : Kept s t
  answer : gpr t 0 = BitVec.ofNat 64 raw.length
  bytes : Resident t.external rawPtr raw
  change : Binary.Change s t dataStart (stackPtr s).toNat
  fixed : Fixed s t
  keep : ∀ a : Word, 0x100166691 ≤ a.toNat → a.toNat < 0x100fe7db0 →
    PhysicalMemory.read t.external a = PhysicalMemory.read s.external a
  erased : Resident t.external (localBase s) (List.replicate 1408 0)
  input : Resident t.external inBuf (List.replicate 16396 0)
  line : Resident t.external lineBuf (List.replicate 8193 0)
  finish : ∃ a v u f, AfterErases a v u ∧ Secure.Finished (restricted env false) u f ∧ Walk f t
  arena : Secure.ZeroArena s.external → Secure.ZeroArena t.external
  provenance : ∃ es o written, PostWitness env d s t key body raw es o ∧
    RawWrites s t 0 written ∧ written.Sublist o.blocks.flatten

omit [Bindings] trans event [MemoryModel σ] [DataModel σ] in
theorem clearedInputWord {m : σ} (h : Resident m inBuf (List.replicate 16396 0))
    (k : Nat) (bound : k+4 ≤ 16396) : memLoad m (bump inBuf k) 32 = 0 := by
  have byte (i : Nat) (lt : i < 4) : memByte m (bump (bump inBuf k) i) = 0 := by
    rw [← bump_add,memByte,h (k+i) (by rw [List.length_replicate]; omega),List.getElem_replicate]
    rfl
  have zero := byte 0 (by decide)
  rw [bump_zero] at zero
  have one : memByte m (bump inBuf k + 1) = 0 := byte 1 (by decide)
  have two : memByte m (bump inBuf k + 2) = 0 := byte 2 (by decide)
  have three : memByte m (bump inBuf k + 3) = 0 := byte 3 (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [word32,zero,one,two,three]
  rfl

theorem PostDelta.load {x : Word} {n : Nat} (h : PostDelta s t hi)
    (left : 0x10016067c ≤ x.toNat) (right : x.toNat + n/8 ≤ 0x1013e7db0) :
    memLoad t.external x n = memLoad s.external x n := by
  apply memLoad_congr
  intro k lt
  have bound : k < n / 8 := lt
  unfold memByte
  rw [h.keep] <;> rw [BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega

theorem ParserAccess.move (p : ParserAccess s) (h : PostDelta s t hi) : ParserAccess t :=
  ⟨p.space.move h.change,p.output.move h.change,
    (h.load (x := atPtr) (n := 32) (by decide) (by decide)).trans p.atZero,
    (h.load (x := endPtr) (n := 32) (by decide) (by decide)).trans p.endZero,
    (h.load (by decide) (by decide)).trans p.metaZero⟩

theorem ParserAccess.empty (p : ParserAccess s) : ReadAhead s [] :=
  ⟨by rw [p.atZero,p.endZero]; rfl,by rw [p.endZero]; decide,
    ⟨fun i lt => by simp at lt,fun i lt => by simp at lt⟩⟩

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
