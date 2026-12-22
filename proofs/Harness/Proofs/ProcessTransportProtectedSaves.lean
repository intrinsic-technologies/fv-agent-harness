import Harness.Proofs.ProcessScrubCleanWalk
import Harness.Proofs.ProcessTransportCertStore
import Harness.Proofs.ProcessTransportSave
import Harness.Proofs.ProcessTransportProtectedStableSpec
import Harness.Proofs.HighMainCertDepthPath

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.SendTrace
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
local notation "Fr" => Launch.Machine.Frame

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    {s t u : X86.State σ} {top larger i : Nat}

structure Track (top : Nat) (s t : X86.State σ) : Prop where
  protectedPath : CleanProtectedWalk s t
  stable : StableWalk top s t
  depth : DepthWalk top s t

attribute [local instance] SiteScope.noFill

theorem Track.pair (h : ProtectedWalk s t ∧ StableWalk top s t ∧ DepthWalk top s t) :
    Track top s t := ⟨h.1,h.2.1,h.2.2⟩

theorem Track.push (step : stepTo s t)
    (h : ProtectedWalk s t ∧ StableWalk (stackPtr s).toNat s t) :
    Track (stackPtr s).toNat s t := ⟨h.1,h.2,.one step (Nat.le_refl _)⟩

theorem Track.walk (h : Track top s t) : CertWalk s t := h.protectedPath.walk

theorem Track.mono (h : Track top s t) (le : top ≤ larger) : Track larger s t :=
  ⟨h.protectedPath,h.stable.mono le,h.depth.mono le⟩

theorem Track.join (h : Track top s t) (k : Track top t u) : Track top s u :=
  ⟨h.protectedPath.join k.protectedPath,h.stable.join k.stable,h.depth.join k.depth⟩

theorem Track.read (p : DepthPath 0 s t i) (le : (stackPtr s).toNat ≤ top) : Track top s t :=
  ⟨p.safe,p.stable.mono (Nat.zero_le _),p.depth.mono le⟩

structure FlatTrack (top : Nat) (s t : X86.State σ) : Prop where
  protectedPath : CleanProtectedWalk s t
  stable : StableWalk top s t
  depth : DepthWalk (stackPtr s).toNat s t
  sp : stackPtr t = stackPtr s

theorem FlatTrack.walk (h : FlatTrack top s t) : CertWalk s t := h.protectedPath.walk

theorem FlatTrack.read (p : DepthPath 0 s t i) : FlatTrack top s t :=
  ⟨p.safe,p.stable.mono (Nat.zero_le _),p.depth,p.sp⟩

theorem FlatTrack.store [DataModel σ] {n : Nat} {x : Word} {v : BitVec n}
    (w : PacketStore s t i x v) (h : ProtectedWalk s t ∧ StableWalk top s t) :
    FlatTrack top s t :=
  ⟨h.1,h.2,.one w.next (Nat.le_refl _),congrFun w.regs 4⟩

theorem FlatTrack.join (h : FlatTrack top s t) (k : FlatTrack top t u) : FlatTrack top s u :=
  ⟨h.protectedPath.join k.protectedPath,h.stable.join k.stable,
    h.depth.join (k.depth.mono (Nat.le_of_eq (congrArg BitVec.toNat h.sp))),k.sp.trans h.sp⟩

theorem FlatTrack.bound (h : FlatTrack top s t) (le : top ≤ larger)
    (upper : (stackPtr s).toNat ≤ larger) : Track larger s t :=
  ⟨h.protectedPath,h.stable.mono le,h.depth.mono upper⟩
end

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ}
    {i j k n depth : Nat} {vs : List Word}

omit [DataModel σ] in
theorem ordinaryStablePath (p : StablePath (zone := SiteScope.noFill) 0 s t i) :
    CertPath s t i := by
  obtain ⟨⟨⟨pos,walk,mem⟩,_⟩,_⟩ := p
  exact ⟨pos,CleanProtectedWalk.forgetWalk walk,mem⟩

omit [DataModel σ] in
theorem asStable (p : DepthPath (zone := SiteScope.noFill) 0 s t i) :
    StablePath (zone := SiteScope.noFill) 0 s t i := by
  obtain ⟨path,_,_⟩ := p
  exact path

omit [DataModel σ] in
theorem ordinaryPath (p : DepthPath (zone := SiteScope.noFill) 0 s t i) : CertPath s t i :=
  ordinaryStablePath (asStable p)

omit [DataModel σ] in
theorem stableAtZero (p : StablePath (zone := SiteScope.noFill) 0 s t i) :
    StableWalk 0 s t := by
  obtain ⟨_,stable⟩ := p
  exact stable

omit [DataModel σ] in
theorem pathStable (p : DepthPath (zone := SiteScope.noFill) 0 s t i) :
    StableWalk 0 s t :=
  stableAtZero (asStable p)

theorem ordinaryStore {x : Word} {v : BitVec n}
    (w : PacketStore (zone := SiteScope.noFill) s t j x v) : PacketStore s t j x v := by
  obtain ⟨store,step⟩ := w
  exact ⟨store,CleanProtectedWalk.step step⟩

theorem checkedStore {x : Word} {v : BitVec n} (w : PacketStore s t j x v)
    (miss : s.RIP ≠ pcAt 0x90) : PacketStore (zone := SiteScope.noFill) s t j x v :=
  PacketStore.mk (zone := SiteScope.noFill) w.toPutBlock (CleanProtectedWalk.ofStep w.cert miss)

attribute [local instance] SiteScope.noFill

structure ProtectedSaves (root t : X86.State σ) (i n depth : Nat) (vs : List Word) :
    Prop extends Saves root t i n depth vs where
  safe : Track (stackPtr root).toNat root t

variable [Separate σ] [StackModel σ]

theorem sendSaves (protect : StablePush) (p : Fr s 0x3f4 (n+6) vs)
    (low : Launch.Machine.srcEnd + 48 ≤ (stackPtr s).toNat) :
    ∃ t, ProtectedSaves s t 0x401 n 48
      (gpr s 3 :: gpr s 12 :: gpr s 13 :: gpr s 14 :: gpr s 15 :: gpr s 5 :: vs) := by
  have entry : At s 0x3f4 := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨a,ea⟩ := (entry.site (pinned3f4 p.wide)).pushReg p.bank.room 0x3f5 5 1
    (op3f4 p.wide).step (op3f4 p.wide).writes rfl rfl rfl
  have ca := CertStep.ofStep entry (op3f4 p.wide) ⟨entry.ip,p.bank.room⟩
    (pinned3f4 p.wide) (by decide) (by rw [ea.rip]; decide) ea.step
  obtain ⟨qa,_,_⟩ := Clock.pushedFrame p ea
  have atA : At a 0x3f5 := ⟨qa.mapped,qa.ready,p.wide,qa.rip⟩
  obtain ⟨b,pb,gb⟩ := (DepthPath.start (top := 0) atA).edit (op := op3f5 p.wide) 0x3f8 5 (gpr a 4)
    (pinned3f5 p.wide) atA.ip rfl rfl
  have hb := startSaves p ea pb.forget gb
  obtain ⟨c,ec⟩ := (hb.here.site (pinned3f8 p.wide)).pushReg hb.frame.bank.room 0x3fa 15 2
    (op3f8 p.wide).step (op3f8 p.wide).writes rfl rfl rfl
  have cc := CertStep.ofStep hb.here (op3f8 p.wide) ⟨hb.here.ip,hb.frame.bank.room⟩
    (pinned3f8 p.wide) (by decide) (by rw [ec.rip]; decide) ec.step
  have hc := hb.more 15 (by decide) ec
  obtain ⟨d,ed⟩ := (hc.here.site (pinned3fa p.wide)).pushReg hc.frame.bank.room 0x3fc 14 2
    (op3fa p.wide).step (op3fa p.wide).writes rfl rfl rfl
  have cd := CertStep.ofStep hc.here (op3fa p.wide) ⟨hc.here.ip,hc.frame.bank.room⟩
    (pinned3fa p.wide) (by decide) (by rw [ed.rip]; decide) ed.step
  have hd := hc.more 14 (by decide) ed
  obtain ⟨e,ee⟩ := (hd.here.site (pinned3fc p.wide)).pushReg hd.frame.bank.room 0x3fe 13 2
    (op3fc p.wide).step (op3fc p.wide).writes rfl rfl rfl
  have ce := CertStep.ofStep hd.here (op3fc p.wide) ⟨hd.here.ip,hd.frame.bank.room⟩
    (pinned3fc p.wide) (by decide) (by rw [ee.rip]; decide) ee.step
  have he := hd.more 13 (by decide) ee
  obtain ⟨f,ef⟩ := (he.here.site (pinned3fe p.wide)).pushReg he.frame.bank.room 0x400 12 2
    (op3fe p.wide).step (op3fe p.wide).writes rfl rfl rfl
  have cf := CertStep.ofStep he.here (op3fe p.wide) ⟨he.here.ip,he.frame.bank.room⟩
    (pinned3fe p.wide) (by decide) (by rw [ef.rip]; decide) ef.step
  have hf := he.more 12 (by decide) ef
  obtain ⟨g,eg⟩ := (hf.here.site (pinned400 p.wide)).pushReg hf.frame.bank.room 0x401 3 1
    (op400 p.wide).step (op400 p.wide).writes rfl rfl rfl
  have cg := CertStep.ofStep hf.here (op400 p.wide) ⟨hf.here.ip,hf.frame.bank.room⟩
    (pinned400 p.wide) (by decide) (by rw [eg.rip]; decide) eg.step
  have hg := hf.more 3 (by decide) eg
  have wa := Track.push ea.step (protect ca ea (by omega) (by decide))
  have wb := wa.join (Track.read pb (by rw [← pb.sp]; have := hb.sp; omega))
  have wc := wb.join ((Track.push ec.step (protect cc ec (by have := hb.sp; omega) (by decide))).mono (by have := hb.sp; omega))
  have wd := wc.join ((Track.push ed.step (protect cd ed (by have := hc.sp; omega) (by decide))).mono (by have := hc.sp; omega))
  have we := wd.join ((Track.push ee.step (protect ce ee (by have := hd.sp; omega) (by decide))).mono (by have := hd.sp; omega))
  have wf := we.join ((Track.push ef.step (protect cf ef (by have := he.sp; omega) (by decide))).mono (by have := he.sp; omega))
  have wg := wf.join ((Track.push eg.step (protect cg eg (by have := hf.sp; omega) (by decide))).mono (by have := hf.sp; omega))
  exact ⟨g,hg,wg⟩

theorem pushSaves (protect : StablePush) (p : Fr s 0xceb (n+5) vs)
    (low : Launch.Machine.srcEnd + 40 ≤ (stackPtr s).toNat) :
    ∃ t, ProtectedSaves s t 0xcf6 n 40
      (gpr s 3 :: gpr s 12 :: gpr s 14 :: gpr s 15 :: gpr s 5 :: vs) := by
  have entry : At s 0xceb := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨a,ea⟩ := (entry.site (pinnedceb p.wide)).pushReg p.bank.room 0xcec 5 1
    (opceb p.wide).step (opceb p.wide).writes rfl rfl rfl
  have ca := CertStep.ofStep entry (opceb p.wide) ⟨entry.ip,p.bank.room⟩
    (pinnedceb p.wide) (by decide) (by rw [ea.rip]; decide) ea.step
  obtain ⟨qa,_,_⟩ := Clock.pushedFrame p ea
  have atA : At a 0xcec := ⟨qa.mapped,qa.ready,p.wide,qa.rip⟩
  obtain ⟨b,pb,gb⟩ := (DepthPath.start (top := 0) atA).edit (op := opcec p.wide) 0xcef 5 (gpr a 4)
    (pinnedcec p.wide) atA.ip rfl rfl
  have hb := startSaves p ea pb.forget gb
  obtain ⟨c,ec⟩ := (hb.here.site (pinnedcef p.wide)).pushReg hb.frame.bank.room 0xcf1 15 2
    (opcef p.wide).step (opcef p.wide).writes rfl rfl rfl
  have cc := CertStep.ofStep hb.here (opcef p.wide) ⟨hb.here.ip,hb.frame.bank.room⟩
    (pinnedcef p.wide) (by decide) (by rw [ec.rip]; decide) ec.step
  have hc := hb.more 15 (by decide) ec
  obtain ⟨d,ed⟩ := (hc.here.site (pinnedcf1 p.wide)).pushReg hc.frame.bank.room 0xcf3 14 2
    (opcf1 p.wide).step (opcf1 p.wide).writes rfl rfl rfl
  have cd := CertStep.ofStep hc.here (opcf1 p.wide) ⟨hc.here.ip,hc.frame.bank.room⟩
    (pinnedcf1 p.wide) (by decide) (by rw [ed.rip]; decide) ed.step
  have hd := hc.more 14 (by decide) ed
  obtain ⟨e,ee⟩ := (hd.here.site (pinnedcf3 p.wide)).pushReg hd.frame.bank.room 0xcf5 12 2
    (opcf3 p.wide).step (opcf3 p.wide).writes rfl rfl rfl
  have ce := CertStep.ofStep hd.here (opcf3 p.wide) ⟨hd.here.ip,hd.frame.bank.room⟩
    (pinnedcf3 p.wide) (by decide) (by rw [ee.rip]; decide) ee.step
  have he := hd.more 12 (by decide) ee
  obtain ⟨f,ef⟩ := (he.here.site (pinnedcf5 p.wide)).pushReg he.frame.bank.room 0xcf6 3 1
    (opcf5 p.wide).step (opcf5 p.wide).writes rfl rfl rfl
  have cf := CertStep.ofStep he.here (opcf5 p.wide) ⟨he.here.ip,he.frame.bank.room⟩
    (pinnedcf5 p.wide) (by decide) (by rw [ef.rip]; decide) ef.step
  have hf := he.more 3 (by decide) ef
  have wa := Track.push ea.step (protect ca ea (by omega) (by decide))
  have wb := wa.join (Track.read pb (by rw [← pb.sp]; have := hb.sp; omega))
  have wc := wb.join ((Track.push ec.step (protect cc ec (by have := hb.sp; omega) (by decide))).mono (by have := hb.sp; omega))
  have wd := wc.join ((Track.push ed.step (protect cd ed (by have := hc.sp; omega) (by decide))).mono (by have := hc.sp; omega))
  have we := wd.join ((Track.push ee.step (protect ce ee (by have := hd.sp; omega) (by decide))).mono (by have := hd.sp; omega))
  have wf := we.join ((Track.push ef.step (protect cf ef (by have := he.sp; omega) (by decide))).mono (by have := he.sp; omega))
  exact ⟨f,hf,wf⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.SendTrace
