import Harness.Proofs.HighResponseProtectModel
import Harness.Proofs.HighResponseScope
import Harness.Proofs.ProcessScrubWalk
import Harness.Proofs.LibTablesGeneric

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Slot (CPU Mem)

abbrev DecoderGuard.OrdinaryProtectedWalk (s t : CPU) := ProtectedWalk s t
abbrev DecoderGuard.OrdinaryInstruction := ToolsArgs.Instruction Mem
abbrev DecoderGuard.OrdinaryBytes (s : CPU) (addr : Word) (n : Nat) := OperandBytes s addr n
abbrev DecoderGuard.OrdinaryValid (s : CPU) (i len : Nat) (a : AccessAt) := a.Valid s i len

theorem DecoderGuard.Snapshot.writes [DecoderGuard.Guard] {s t : CPU}
    (a : DecoderGuard.Snapshot s.external) (b : DecoderGuard.Snapshot t.external) :
    ProtectedWrite s t := by
  letI : MemoryModel Mem := Virtual.fetch
  letI : DataModel Mem := Virtual.dataModel
  exact ⟨DecoderGuard.Snapshot.keep a b,
    LibFoot.GuestStore.above (DecoderGuard.Snapshot.change a b) (Nat.le_refl _)⟩

namespace DecoderGuard

variable [Guard] {s t u : CPU}

private theorem bytes {addr : Word} {n : Nat} (h : OperandBytes s addr n) :
    OrdinaryBytes s addr n := by
  rcases h with ⟨low,present⟩
  letI : MemoryModel Mem := Virtual.fetch
  exact ⟨low,present⟩

private theorem valid {a : AccessAt} {i len : Nat} (h : a.Valid s i len) :
    OrdinaryValid s i len a := by
  cases a <;> first
    | exact h
    | exact bytes h
    | exact ⟨bytes h.1,h.2⟩

private def lower (op : ToolsArgs.Instruction Mem) : OrdinaryInstruction := by
  refine @ToolsArgs.Instruction.mk Mem _ _ _ _ Virtual.fetch op.off op.raw
    (fun s => ReadyToStep s ∧ op.pre s) op.effect ?_ ?_
  · intro s _ code ok
    obtain ⟨t,st,r,e⟩ := op.step s ok.1 code ok.2
    exact ⟨t,st,ready r,e⟩
  · intro s _ code ok t st
    exact op.writes s ok.1 code ok.2 t st

theorem step (edge : CertStep (zone := DecoderScope.zone) s t) : OrdinaryCert s t := by
  rcases edge with ⟨st,r,op,ip,pin,pre,code,lo,site,safe⟩
  have access := SiteAt.valid (zone := DecoderScope.zone) site
  cases site
  letI : MemoryModel Mem := Virtual.fetch
  refine ⟨st,ready r,lower op,ip,pin,⟨r,pre⟩,code,lo,?_,safe⟩
  constructor <;> first
    | assumption
    | exact True.intro
    | exact fun h => valid (access h.2)

private theorem protect (h : CertWalk (zone := DecoderScope.zone) s u)
    (lastReady : ReadyToStep u) (last : ProtectedTarget u) :
    ReadyToStep s ∧ ProtectedTarget s ∧ OrdinaryProtectedWalk s u := by
  induction h with
  | nil =>
    letI : MemoryModel Mem := Virtual.fetch
    exact ⟨lastReady,last,.nil _⟩
  | @cons a b _ edge _ ih =>
    obtain ⟨r,target,path⟩ := ih lastReady last
    have next := DecoderScope.source edge
    have first := CertStep.ready (zone := DecoderScope.zone) edge
    have keep := Snapshot.writes (s := a) (t := b) first.model.2 r.model.2
    letI : MemoryModel Mem := Virtual.fetch
    exact ⟨first,⟨next.1,next.2.1,fun eq => (next.2.2 eq).elim⟩,
      .cons (step edge) keep target path⟩

theorem walk (h : CertWalk (zone := DecoderScope.zone) s u)
    (lastReady : ReadyToStep u) (last : ProtectedTarget u) : OrdinaryProtectedWalk s u :=
  (protect h lastReady last).2.2

end DecoderGuard
end JobChannel.HTTPS.Agent.ServiceElf.Transport
