import Harness.Proofs.ProcessTransportRecvEntry

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ} {n : Nat} {vs : List Word}

variable [StackModel σ] [Separate σ] {i : Nat}

def savedWords (s : X86.State σ) (vs : List Word) : List Word :=
  gpr s 3 :: gpr s 12 :: gpr s 14 :: gpr s 15 :: gpr s 5 :: vs

structure Start (s t : X86.State σ) (n : Nat) (vs : List Word) : Prop where
  path : CertWalk s t
  frame : Fr t 0xdf0 n (savedWords s vs)
  depth : (stackPtr t).toNat + 40 = (stackPtr s).toNat
  delta : Binary.Change s t floor (stackPtr s).toNat
  saves : Binary.Change s t ((stackPtr s).toNat-40) (stackPtr s).toNat
  timeout : gpr t 3 = gpr s 2
  cap : gpr t 15 = gpr s 6
  buf : gpr t 14 = gpr s 7
  r13 : gpr t 13 = gpr s 13

omit [StackModel σ] [Separate σ] in
private theorem frameAt (p : Fr s i n vs) : At s i := ⟨p.mapped,p.ready,p.wide,p.rip⟩

theorem start (p : Fr s 0xddc (n+5) vs) : ∃ t, Start s t n vs := by
  obtain ⟨a,ea⟩ := ((frameAt p).site (pinnedddc p.wide)).pushReg p.bank.room 0xddd 5 1
    (opddc p.wide).step (opddc p.wide).writes rfl rfl rfl
  obtain ⟨fa,da,ma⟩ := Clock.pushedFrame p ea
  obtain ⟨b,pb,gb⟩ := (CertPath.start (frameAt fa)).edit (op := opddd p.wide) 0xde0 5 (gpr a 4)
    (pinnedddd p.wide) fa.rip rfl rfl
  have sp : stackPtr b = stackPtr a := by change gpr b 4 = _; rw [gb]; rfl
  have fb : Fr b 0xde0 (n+4) (gpr s 5 :: vs) :=
    ⟨pb.mapped,pb.wide,pb.ready,pb.ip,fa.bank.same sp pb.mem⟩
  obtain ⟨c,ec⟩ := ((frameAt fb).site (pinnedde0 p.wide)).pushReg fb.bank.room 0xde2 15 2
    (opde0 p.wide).step (opde0 p.wide).writes rfl rfl rfl
  obtain ⟨fc,dc,mc⟩ := Clock.pushedFrame fb ec
  obtain ⟨d,ed⟩ := ((frameAt fc).site (pinnedde2 p.wide)).pushReg fc.bank.room 0xde4 14 2
    (opde2 p.wide).step (opde2 p.wide).writes rfl rfl rfl
  obtain ⟨fd,dd,md⟩ := Clock.pushedFrame fc ed
  obtain ⟨e,ee⟩ := ((frameAt fd).site (pinnedde4 p.wide)).pushReg fd.bank.room 0xde6 12 2
    (opde4 p.wide).step (opde4 p.wide).writes rfl rfl rfl
  obtain ⟨fe,de,me⟩ := Clock.pushedFrame fd ee
  obtain ⟨f,ef⟩ := ((frameAt fe).site (pinnedde6 p.wide)).pushReg fe.bank.room 0xde7 3 1
    (opde6 p.wide).step (opde6 p.wide).writes rfl rfl rfl
  obtain ⟨ff,df,mf⟩ := Clock.pushedFrame fe ef
  have below := ((dc.add dd).add de).add df
  have before (j : Reg) (off : j ≠ 4) (odd : j ≠ 5) : gpr b j = gpr s j := by
    rw [gb,setReg,ite_eq_right odd]
    exact da.saved j (by simpa using off)
  have bx : gpr e 3 = gpr s 3 :=
    (((dc.add dd).add de).saved 3 (by decide)).trans (before 3 (by decide) (by decide))
  have r12 : gpr d 12 = gpr s 12 :=
    ((dc.add dd).saved 12 (by decide)).trans (before 12 (by decide) (by decide))
  have r14 : gpr c 14 = gpr s 14 :=
    (dc.saved 14 (by decide)).trans (before 14 (by decide) (by decide))
  rw [bx,r12,r14,before 15 (by decide) (by decide)] at ff
  obtain ⟨t,pt,tm,cap,buf,k⟩ := saveArguments (frameAt ff)
  have top : stackPtr t = stackPtr f := k 4 (by decide)
  have depth : (stackPtr f).toNat + 32 = (stackPtr b).toNat := below.rsp
  have base : (stackPtr a).toNat + 8 = (stackPtr s).toNat := da.rsp
  rw [sp] at depth
  have delta := below.delta
  rw [sp] at delta
  have rc : (stackPtr c).toNat + 8 = (stackPtr b).toNat := dc.rsp
  have rd : (stackPtr d).toNat + 8 = (stackPtr c).toNat := dd.rsp
  have re : (stackPtr e).toNat + 8 = (stackPtr d).toNat := de.rsp
  rw [sp] at mc rc
  have ch : Binary.Change s t ((stackPtr s).toNat-40) (stackPtr s).toNat :=
    ((((((ma.expand (by omega) (Nat.le_refl _)).then (.still pb.mem)).then
      (mc.expand (by omega) (by omega))).then (md.expand (by omega) (by omega))).then
      (me.expand (by omega) (by omega))).then (mf.expand (by omega) (by omega))).then
      (.still pt.mem)
  have cea := CertStep.ofStep (frameAt p) (opddc p.wide)
    ⟨p.rip,p.bank.room⟩ (pinnedddc p.wide) (by decide)
    (by rw [ea.rip]; decide) ea.step
  have cec := CertStep.ofStep (frameAt fb) (opde0 p.wide)
    ⟨fb.rip,fb.bank.room⟩ (pinnedde0 p.wide) (by decide)
    (by rw [ec.rip]; decide) ec.step
  have ced := CertStep.ofStep (frameAt fc) (opde2 p.wide)
    ⟨fc.rip,fc.bank.room⟩ (pinnedde2 p.wide) (by decide)
    (by rw [ed.rip]; decide) ed.step
  have cee := CertStep.ofStep (frameAt fd) (opde4 p.wide)
    ⟨fd.rip,fd.bank.room⟩ (pinnedde4 p.wide) (by decide)
    (by rw [ee.rip]; decide) ee.step
  have cef := CertStep.ofStep (frameAt fe) (opde6 p.wide)
    ⟨fe.rip,fe.bank.room⟩ (pinnedde6 p.wide) (by decide)
    (by rw [ef.rip]; decide) ef.step
  refine ⟨t,CertWalk.cons cea (pb.walk.join (.cons cec (.cons ced (.cons cee (.cons cef pt.walk))))),
    ⟨pt.mapped,pt.wide,pt.ready,pt.ip,ff.bank.same top pt.mem⟩,
    by rw [top]; omega,
    ((da.delta.then (.still pb.mem)).then
      (delta.expand (Nat.le_refl _) (by omega))).then (.still pt.mem),ch,?_,?_,?_,?_⟩
  · rw [tm,below.saved 2 (by decide),before 2 (by decide) (by decide)]
  · rw [cap,below.saved 6 (by decide),before 6 (by decide) (by decide)]
  · rw [buf,below.saved 7 (by decide),before 7 (by decide) (by decide)]
  · rw [k 13 (by decide),below.saved 13 (by decide),before 13 (by decide) (by decide)]

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
