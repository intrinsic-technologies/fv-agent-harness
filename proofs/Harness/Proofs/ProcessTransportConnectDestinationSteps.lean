import Harness.Proofs.ProcessTransportConnectConfig

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

open Secure.Setup
variable {s : Slot.CPU}

theorem serviceNoLam (s : Slot.CPU) (h : ReadyToStep s) :
    Prelude.ReportsCPUFeature Bindings.processor s CPUID_LAM_Encoding false := by
  have ready : Virtual.Ok s := h.model
  exact ready.lam

theorem socketProfileWord {n : Nat} {v : Word} (policy : PolicyMapped s)
    (pin : RoSlice n (immBytes 64 v)) (area : Slot.Area (pcAt n) 8) :
    TableWord s (pcAt n) v := by
  have data := (policy.source pin).data
  have byteAt (i : Nat) (hi : i < 8) :
      PhysicalMemory.read s.external (bump (pcAt n) i) = some (storedByte v i) := by
    rw [data i (by rw [immBytes_length]; exact hi)]
    apply congrArg some
    simp only [immBytes, List.getElem_map, List.getElem_range]
    apply UInt8.toNat_inj.mp
    simp [storedByte, immByte, BitVec.extractLsb'_toNat]
  refine ⟨⟨area.limit,?_⟩,?_⟩
  · change Virtual.Usable s.external (pcAt n) 8
    refine ⟨area.span,?_⟩
    intro i hi
    change (PhysicalMemory.read s.external (bump (pcAt n) i)).isSome
    rw [byteAt i hi]
    trivial
  · apply memLoad_eq_of_memByte (by decide)
    intro i hi
    change (PhysicalMemory.read s.external (bump (pcAt n) i)).getD 0 = _
    rw [byteAt i hi, Option.getD_some]

theorem destinationSteps (p : Setup.State s 0x1519) :
    ∃ t, Setup.State t 0x1546 ∧ SetupLink s t ∧ Saved s t ∧
      gpr t 15 = stackPtr t ∧ Fields t (stackPtr t) := by
  have readLastWord := socketProfileWord p.access.policy roLastWord (by unfold Slot.Area; decide)
  obtain ⟨a,pa,ga,la⟩ := configEdit (op := op1519 serviceNoLam) p.here.start 0x1523 0
    (memLoad s.external (pcAt 0x2d490) 64) (pinned1519 serviceNoLam) ⟨p.rip,readLastWord.1⟩ rfl rfl
    (plain := fun hp => OperandBytes.read hp.2)
  rw [readLastWord.2] at ga
  obtain ⟨b,pb,gb,lb⟩ := configEdit (op := op1523 p.wide) pa 0x1527 15 (gpr a 5 + (-64#64))
    (pinned1523 p.wide) pa.ip rfl rfl
  have sp : gpr b 4 = gpr s 4 := by rw [gb,ga]; rfl
  have q := p.advance pb sp (by rw [gb,ga]; exact p.bx) (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  have ptr : gpr b 15 = stackPtr b := by
    rw [gb,ga]
    change gpr s 5 + (-64#64) = gpr b 4
    rw [sp,p.bp,BitVec.add_assoc,show (64 : Word) + (-64#64) = 0#64 by decide,BitVec.add_zero]; rfl
  have high := q.fit
  have last : (stackPtr b+16).toNat = (stackPtr b).toNat+16 := by
    rw [BitVec.toNat_add_of_lt] <;> simp only [show (16 : Word).toNat = 16 by rfl] <;> omega
  have w : DataWritable b (gpr b 15 + 16) 8 := by rw [ptr]; exact q.three
  obtain ⟨c,pc,sc,gc,dc,cc,z,_⟩ := slot (op := op1527 p.wide) q 0x152b
    (gpr b 15+16) (gpr b 0) (pinned1527 p.wide) ⟨q.rip,w⟩ rfl rfl w
    (by rw [ptr,last]; omega) (by rw [ptr,last]; omega)
  have lc := SetupLink.one (ServiceStep.ofStep q.here (op1527 p.wide)
    ⟨q.rip,w⟩ (pinned1527 p.wide) sc (pos := by change 0 < 4; decide)
    (flow := by rw [pc.rip]; decide)) pc.rip cc (by rw [ptr,last]; have := q.top; omega)
  rw [ptr,gb,ga] at z
  have readMiddleWord := socketProfileWord pc.access.policy roMiddleWord (by unfold Slot.Area; decide)
  obtain ⟨d,pd,gd,ld⟩ := configEdit (op := op152b serviceNoLam) pc.here.start 0x1535 0
    (memLoad c.external (pcAt 0x2d488) 64) (pinned152b serviceNoLam) ⟨pc.rip,readMiddleWord.1⟩ rfl rfl
    (plain := fun hp => OperandBytes.read hp.2)
  rw [readMiddleWord.2] at gd
  have sd : gpr d 4 = gpr c 4 := by rw [gd]; rfl
  have qd := pc.advance pd sd (by rw [gd]; exact pc.bx) (by rw [gd]; rfl) (by rw [gd]; rfl)
  have spd : stackPtr d = stackPtr b := (show stackPtr d = stackPtr c from sd).trans dc.sp
  have yd : gpr d 15 = stackPtr b := by rw [gd,gc]; exact ptr
  have mid : (stackPtr b+8).toNat = (stackPtr b).toNat+8 := by
    rw [BitVec.toNat_add_of_lt] <;> simp only [show (8 : Word).toNat = 8 by rfl] <;> omega
  have wd : DataWritable d (gpr d 15 + 8) 8 := by rw [yd,← spd]; exact qd.two
  obtain ⟨e,pe,se,ge,de,ce,y,_⟩ := slot (op := op1535 p.wide) qd 0x1539
    (gpr d 15+8) (gpr d 0) (pinned1535 p.wide) ⟨qd.rip,wd⟩ rfl rfl wd
    (by rw [yd,mid,spd]; omega) (by rw [yd,mid,spd]; omega)
  have le := SetupLink.one (ServiceStep.ofStep qd.here (op1535 p.wide)
    ⟨qd.rip,wd⟩ (pinned1535 p.wide) se (pos := by change 0 < 4; decide)
    (flow := by rw [pe.rip]; decide)) pe.rip ce (by rw [yd,mid]; have := q.top; omega)
  rw [yd,mid] at ce
  rw [yd,gd] at y
  have readFirstWord := socketProfileWord pe.access.policy roFirstWord (by unfold Slot.Area; decide)
  obtain ⟨f,pf,gf,lf⟩ := configEdit (op := op1539 serviceNoLam) pe.here.start 0x1543 0
    (memLoad e.external (pcAt 0x2d480) 64) (pinned1539 serviceNoLam) ⟨pe.rip,readFirstWord.1⟩ rfl rfl
    (plain := fun hp => OperandBytes.read hp.2)
  rw [readFirstWord.2] at gf
  have sf : gpr f 4 = gpr e 4 := by rw [gf]; rfl
  have qf := pe.advance pf sf (by rw [gf]; exact pe.bx) (by rw [gf]; rfl) (by rw [gf]; rfl)
  have spf : stackPtr f = stackPtr b :=
    (show stackPtr f = stackPtr e from sf).trans (de.sp.trans spd)
  have xf : gpr f 15 + 0#64 = stackPtr b := by rw [BitVec.add_zero,gf,ge]; exact yd
  have wf : DataWritable f (gpr f 15 + 0#64) 8 := by rw [xf,← spf]; exact qf.one
  obtain ⟨t,pt,st,gt,dt,ct,_,m⟩ := slot (op := op1543 p.wide) qf 0x1546
    (gpr f 15+0#64) (gpr f 0) (pinned1543 p.wide) ⟨qf.rip,wf⟩ rfl rfl wf
    (by rw [xf,spf]; omega) (by rw [xf,spf]; omega)
  have lt := SetupLink.one (ServiceStep.ofStep qf.here (op1543 p.wide)
    ⟨qf.rip,wf⟩ (pinned1543 p.wide) st (pos := by change 0 < 3; decide)
    (flow := by rw [pt.rip]; decide)) pt.rip ct (by rw [xf]; exact q.top)
  rw [xf] at ct
  rw [xf,gf] at m
  rw [xf] at wf
  have saved := (((((Saved.same pb.mem sp).join dc).join (.same pd.mem sd)).join de).join
    (.same pf.mem sf)).join dt
  refine ⟨t,pt,(((((la.join lb).join lc).join ld).join le).join lf).join lt,saved,?_,?_⟩
  · rw [dt.sp,spf,gt,← xf,BitVec.add_zero]
  rw [dt.sp,spf]
  refine ⟨field16 wf m,?_,?_⟩
  · rw [Secure.loadAbove (x := stackPtr b+8) (n := 64) ct (by omega) (by rw [mid]; omega),pf.mem]
    exact y
  · rw [Secure.loadAbove (x := stackPtr b+16) (n := 64) ct (by omega) (by rw [last]; omega),pf.mem,
      Secure.loadAbove (x := stackPtr b+16) (n := 64) ce (by omega) (by rw [last]; omega),pd.mem]
    exact z

end JobChannel.HTTPS.Agent.ServiceElf.Transport
