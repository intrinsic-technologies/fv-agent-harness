import Harness.Proofs.ProcessTransportSendOps
import Harness.Proofs.ProcessTransportPushOps
import Harness.Proofs.ServiceElfClockAsk

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ}
    {i j k n depth : Nat} {vs : List Word}

structure Saves (root t : X86.State σ) (i n depth : Nat) (vs : List Word) : Prop where
  frame : Fr t i n vs
  path : Walk root t
  keep : Keep root t [4,5]
  bp : gpr t 5 = stackPtr root - 8
  sp : (stackPtr t).toNat + depth = (stackPtr root).toNat
  delta : Binary.Change root t ((stackPtr t).toNat) (stackPtr root).toNat

theorem Saves.here (h : Saves root s i n depth vs) : At s i :=
  ⟨h.frame.mapped,h.frame.ready,h.frame.wide,h.frame.rip⟩

variable [Separate σ]

theorem startSaves (p : Fr s i (n+1) vs) (push : Pushed s t j (gpr s 5))
    (mov : Http.Cpu.Path t u k) (regs : gpr u = setReg (gpr t) 5 (gpr t 4)) :
    Saves s u k n 8 (gpr s 5 :: vs) := by
  obtain ⟨q,d,ch⟩ := Clock.pushedFrame p push
  have st : stackPtr u = stackPtr t := by change gpr u 4 = _; rw [regs]; rfl
  have sp : (stackPtr t).toNat+8 = (stackPtr s).toNat := d.rsp
  refine ⟨⟨mov.mapped,p.wide,mov.ready,mov.ip,q.bank.same st mov.mem⟩,d.path.join mov.walk,
    ?_,?_,by rw [st]; exact sp,?_⟩
  · intro r free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [regs]
    simp only [setReg,free.2,ite_false]
    exact push.keep r (by simpa only [List.mem_singleton] using free.1)
  · rw [regs]
    exact push.sp
  · rw [st]
    exact (ch.expand (by omega) (Nat.le_refl _)).then (.still mov.mem)

theorem Saves.more (h : Saves root s i (n+1) depth vs) (r : Reg) (ok : r ∉ ([4,5] : List Reg))
    (push : Pushed s t j (gpr s r)) :
    Saves root t j n (depth+8) (gpr root r :: vs) := by
  obtain ⟨q,d,ch⟩ := Clock.pushedFrame h.frame push
  rw [h.keep r ok] at q
  have sp : (stackPtr t).toNat+8 = (stackPtr s).toNat := d.rsp
  have high := h.sp
  refine ⟨q,h.path.join d.path,?_,(push.keep 5 (by decide)).trans h.bp,by omega,?_⟩
  · intro a free
    exact (push.keep a (fun mem => free (by
      simp only [List.mem_singleton] at mem
      exact List.mem_cons.mpr (.inl mem)))).trans (h.keep a free)
  · exact (h.delta.expand (by omega) (Nat.le_refl _)).then (ch.expand (by omega) (by omega))

variable [StackModel σ]

theorem sendSaves (p : Fr s 0x3f4 (n+6) vs) :
    ∃ t, Saves s t 0x401 n 48
      (gpr s 3 :: gpr s 12 :: gpr s 13 :: gpr s 14 :: gpr s 15 :: gpr s 5 :: vs) := by
  have entry : At s 0x3f4 := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨a,ea⟩ := (entry.site (pinned3f4 p.wide)).pushReg p.bank.room 0x3f5 5 1
    (op3f4 p.wide).step (op3f4 p.wide).writes rfl rfl rfl
  obtain ⟨qa,_,_⟩ := Clock.pushedFrame p ea
  have atA : At a 0x3f5 := ⟨qa.mapped,qa.ready,p.wide,qa.rip⟩
  obtain ⟨b,pb,gb⟩ := atA.start.edit (op := op3f5 p.wide) 0x3f8 5 (gpr a 4)
    (pinned3f5 p.wide) atA.ip rfl rfl
  have hb := startSaves p ea pb gb
  obtain ⟨c,ec⟩ := (hb.here.site (pinned3f8 p.wide)).pushReg hb.frame.bank.room 0x3fa 15 2
    (op3f8 p.wide).step (op3f8 p.wide).writes rfl rfl rfl
  have hc := hb.more 15 (by decide) ec
  obtain ⟨d,ed⟩ := (hc.here.site (pinned3fa p.wide)).pushReg hc.frame.bank.room 0x3fc 14 2
    (op3fa p.wide).step (op3fa p.wide).writes rfl rfl rfl
  have hd := hc.more 14 (by decide) ed
  obtain ⟨e,ee⟩ := (hd.here.site (pinned3fc p.wide)).pushReg hd.frame.bank.room 0x3fe 13 2
    (op3fc p.wide).step (op3fc p.wide).writes rfl rfl rfl
  have he := hd.more 13 (by decide) ee
  obtain ⟨f,ef⟩ := (he.here.site (pinned3fe p.wide)).pushReg he.frame.bank.room 0x400 12 2
    (op3fe p.wide).step (op3fe p.wide).writes rfl rfl rfl
  have hf := he.more 12 (by decide) ef
  obtain ⟨g,eg⟩ := (hf.here.site (pinned400 p.wide)).pushReg hf.frame.bank.room 0x401 3 1
    (op400 p.wide).step (op400 p.wide).writes rfl rfl rfl
  have hg := hf.more 3 (by decide) eg
  exact ⟨g,hg⟩

theorem pushSaves (p : Fr s 0xceb (n+5) vs) :
    ∃ t, Saves s t 0xcf6 n 40
      (gpr s 3 :: gpr s 12 :: gpr s 14 :: gpr s 15 :: gpr s 5 :: vs) := by
  have entry : At s 0xceb := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨a,ea⟩ := (entry.site (pinnedceb p.wide)).pushReg p.bank.room 0xcec 5 1
    (opceb p.wide).step (opceb p.wide).writes rfl rfl rfl
  obtain ⟨qa,_,_⟩ := Clock.pushedFrame p ea
  have atA : At a 0xcec := ⟨qa.mapped,qa.ready,p.wide,qa.rip⟩
  obtain ⟨b,pb,gb⟩ := atA.start.edit (op := opcec p.wide) 0xcef 5 (gpr a 4)
    (pinnedcec p.wide) atA.ip rfl rfl
  have hb := startSaves p ea pb gb
  obtain ⟨c,ec⟩ := (hb.here.site (pinnedcef p.wide)).pushReg hb.frame.bank.room 0xcf1 15 2
    (opcef p.wide).step (opcef p.wide).writes rfl rfl rfl
  have hc := hb.more 15 (by decide) ec
  obtain ⟨d,ed⟩ := (hc.here.site (pinnedcf1 p.wide)).pushReg hc.frame.bank.room 0xcf3 14 2
    (opcf1 p.wide).step (opcf1 p.wide).writes rfl rfl rfl
  have hd := hc.more 14 (by decide) ed
  obtain ⟨e,ee⟩ := (hd.here.site (pinnedcf3 p.wide)).pushReg hd.frame.bank.room 0xcf5 12 2
    (opcf3 p.wide).step (opcf3 p.wide).writes rfl rfl rfl
  have he := hd.more 12 (by decide) ee
  obtain ⟨f,ef⟩ := (he.here.site (pinnedcf5 p.wide)).pushReg he.frame.bank.room 0xcf6 3 1
    (opcf5 p.wide).step (opcf5 p.wide).writes rfl rfl rfl
  have hf := he.more 3 (by decide) ef
  exact ⟨f,hf⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
