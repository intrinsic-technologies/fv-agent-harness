import Harness.Proofs.ProcessTransportPollProtectedClean
import Harness.Proofs.ProcessTransportRecvSafeDrain
import Harness.Proofs.HighMainClockDepthCall
import Harness.Proofs.HighMainClockDepthReturn

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter
open ServiceElf.Ops Http.Cpu
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
local notation "Fr" => Launch.Machine.Frame

variable {s t root a b u : Slot.CPU} {n k : Nat} {vs : List Word}
    {z : Socket} {p : Peer} {cfg : FilterConfig}

variable {env : Secure.Environment Slot.Mem} {value : Clock.Reading}

theorem safeArguments (p : At s 0xde7) :
    ∃ t, DepthPath 0 s t 0xdf0 ∧ gpr t 3 = gpr s 2 ∧
      gpr t 15 = gpr s 6 ∧ gpr t 14 = gpr s 7 ∧ Keep s t [3,14,15] := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := opde7 p.wide) 0xdea 3 (gpr s 2)
    (pinnedde7 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := opdea p.wide) 0xded 15 (gpr a 6)
    (pinneddea p.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.edit (op := opded p.wide) 0xdf0 14 (gpr b 7)
    (pinnedded p.wide) pb.ip rfl rfl
  refine ⟨t,pt,by rw [gt,gb,ga]; rfl,by rw [gt,gb,ga]; rfl,by rw [gt,gb,ga]; rfl,?_⟩
  intro j free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  rw [gt,gb,ga]
  simp only [setReg,free.1,free.2.1,free.2.2,ite_false]

theorem safeDeadline (p : At s 0xdf5) :
    ∃ t, DepthPath 0 s t 0xe06 ∧ gpr t 12 = deadline (gpr s 3) (gpr s 0) ∧
      gpr t 3 = -1 ∧ Keep s t [3,12] := by
  obtain ⟨a,pa,ga⟩ := (DepthPath.start (top := 0) p).edit (op := opdf5 p.wide) 0xdfc 12
    (BitVec.ofInt 64 ((gpr s 3).toInt * (1000000 : Word).toInt))
    (pinneddf5 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := opdfc p.wide) 0xdff 12 (gpr a 12 + gpr a 0)
    (pinneddfc p.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.edit (op := opdff p.wide) 0xe06 3 (-1)
    (pinneddff p.wide) pb.ip rfl rfl
  refine ⟨t,pt,by rw [gt,gb,ga]; rfl,by rw [gt]; rfl,?_⟩
  intro j free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  rw [gt,gb,ga]
  simp only [setReg,free.1,free.2,ite_false]

theorem safeStart (p : Fr s 0xddc (n+5) vs)
    (space : Launch.Machine.srcEnd + 40 ≤ (stackPtr s).toNat) :
    ∃ t, Start s t n vs ∧ KeptWalk (stackPtr s).toNat (stackPtr s).toNat s t := by
  obtain ⟨a,ea⟩ := ((atFrame p).site (pinnedddc p.wide)).pushReg p.bank.room 0xddd 5 1
    (opddc p.wide).step (opddc p.wide).writes rfl rfl rfl
  obtain ⟨fa,da,ma⟩ := Clock.pushedFrame p ea
  obtain ⟨b,pb,gb⟩ := (DepthPath.start (top := 0) (atFrame fa)).edit (op := opddd p.wide) 0xde0 5 (gpr a 4)
    (pinnedddd p.wide) fa.rip rfl rfl
  have sp : stackPtr b = stackPtr a := by change gpr b 4 = _; rw [gb]; rfl
  have fb : Fr b 0xde0 (n+4) (gpr s 5 :: vs) :=
    ⟨pb.mapped,pb.wide,pb.ready,pb.ip,fa.bank.same sp pb.mem⟩
  obtain ⟨c,ec⟩ := ((atFrame fb).site (pinnedde0 p.wide)).pushReg fb.bank.room 0xde2 15 2
    (opde0 p.wide).step (opde0 p.wide).writes rfl rfl rfl
  obtain ⟨fc,dc,mc⟩ := Clock.pushedFrame fb ec
  obtain ⟨d,ed⟩ := ((atFrame fc).site (pinnedde2 p.wide)).pushReg fc.bank.room 0xde4 14 2
    (opde2 p.wide).step (opde2 p.wide).writes rfl rfl rfl
  obtain ⟨fd,dd,md⟩ := Clock.pushedFrame fc ed
  obtain ⟨e,ee⟩ := ((atFrame fd).site (pinnedde4 p.wide)).pushReg fd.bank.room 0xde6 12 2
    (opde4 p.wide).step (opde4 p.wide).writes rfl rfl rfl
  obtain ⟨fe,de,me⟩ := Clock.pushedFrame fd ee
  obtain ⟨f,ef⟩ := ((atFrame fe).site (pinnedde6 p.wide)).pushReg fe.bank.room 0xde7 3 1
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
  obtain ⟨t,pt,tm,cap,buf,k⟩ := safeArguments (atFrame ff)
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
  have cea := CertStep.ofStep (atFrame p) (opddc p.wide)
    ⟨p.rip,p.bank.room⟩ (pinnedddc p.wide) (by decide)
    (by rw [ea.rip]; decide) ea.step
  have cec := CertStep.ofStep (atFrame fb) (opde0 p.wide)
    ⟨fb.rip,fb.bank.room⟩ (pinnedde0 p.wide) (by decide)
    (by rw [ec.rip]; decide) ec.step
  have ced := CertStep.ofStep (atFrame fc) (opde2 p.wide)
    ⟨fc.rip,fc.bank.room⟩ (pinnedde2 p.wide) (by decide)
    (by rw [ed.rip]; decide) ed.step
  have cee := CertStep.ofStep (atFrame fd) (opde4 p.wide)
    ⟨fd.rip,fd.bank.room⟩ (pinnedde4 p.wide) (by decide)
    (by rw [ee.rip]; decide) ee.step
  have cef := CertStep.ofStep (atFrame fe) (opde6 p.wide)
    ⟨fe.rip,fe.bank.room⟩ (pinnedde6 p.wide) (by decide)
    (by rw [ef.rip]; decide) ef.step
  have wa := KeptWalk.store (top := (stackPtr s).toNat) cea (.stack ma (by omega))
    (protectedAddress fa.rip) ma (by omega)
  have wc := KeptWalk.store (top := (stackPtr s).toNat) cec (.stack mc (by omega))
    (protectedAddress fc.rip) mc (by omega)
  have wd := KeptWalk.store (top := (stackPtr s).toNat) ced (.stack md (by omega))
    (protectedAddress fd.rip) md (by omega)
  have we := KeptWalk.store (top := (stackPtr s).toNat) cee (.stack me (by omega))
    (protectedAddress fe.rip) me (by omega)
  have wf := KeptWalk.store (top := (stackPtr s).toNat) cef (.stack mf (by omega))
    (protectedAddress ff.rip) mf (by omega)
  have walk : KeptWalk (stackPtr s).toNat (stackPtr s).toNat s t :=
    wa.join (((KeptWalk.reads pb).raise (by omega)).join
      ((wc.raise (by rw [sp]; omega)).join ((wd.raise (by omega)).join
      ((we.raise (by omega)).join ((wf.raise (by omega)).join
      ((KeptWalk.reads pt).raise (by omega)))))))
  refine ⟨t,⟨walk.walk,
    ⟨pt.mapped,pt.wide,pt.ready,pt.ip,ff.bank.same top pt.mem⟩,
    by rw [top]; omega,
    ((da.delta.then (.still pb.mem)).then
      (delta.expand (Nat.le_refl _) (by omega))).then (.still pt.mem),ch,?_,?_,?_,?_⟩,walk⟩
  · rw [tm,below.saved 2 (by decide),before 2 (by decide) (by decide)]
  · rw [cap,below.saved 6 (by decide),before 6 (by decide) (by decide)]
  · rw [buf,below.saved 7 (by decide),before 7 (by decide) (by decide)]
  · rw [k 13 (by decide),below.saved 13 (by decide),before 13 (by decide) (by decide)]

theorem safeInitialSample (p : Fr s 0xdf0 (n+6) vs)
    (space : Launch.Machine.srcEnd + 48 ≤ (stackPtr s).toNat) :
    ∃ t a, CertClockCall s t a 0xdf5 ∧ KeptWalk (stackPtr s).toNat (stackPtr s).toNat s a := by
  have h : At s 0xdf0 := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨t,call⟩ := h.call p.bank.room 0x164 0xdf5 0xfffff36f
    (pinneddf0 p.wide) rfl rfl (by decide)
  have edge := CertStep.ofStep h (opdf0 p.wide)
    ⟨h.ip,p.bank.room⟩ (pinneddf0 p.wide) (by decide)
    (by rw [call.rip]; decide) call.step
  obtain ⟨a,c,w,bound,depth⟩ := HighMain.BootTime.callTypedDepth (zone := SiteScope.noFill) p call edge space
  exact ⟨t,a,c,w,bound,depth⟩

theorem safeRepeatedSample (p : Fr s 0xe39 (n+6) vs)
    (space : Launch.Machine.srcEnd + 48 ≤ (stackPtr s).toNat) :
    ∃ t a, CertClockCall s t a 0xe3e ∧ KeptWalk (stackPtr s).toNat (stackPtr s).toNat s a := by
  have h : At s 0xe39 := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨t,call⟩ := h.call p.bank.room 0x164 0xe3e 0xfffff326
    (pinnede39 p.wide) rfl rfl (by decide)
  have edge := CertStep.ofStep h (ope39 p.wide)
    ⟨h.ip,p.bank.room⟩ (pinnede39 p.wide) (by decide)
    (by rw [call.rip]; decide) call.step
  obtain ⟨a,c,w,bound,depth⟩ := HighMain.BootTime.callTypedDepth (zone := SiteScope.noFill) p call edge space
  exact ⟨t,a,c,w,bound,depth⟩

theorem safeInitialized (p : Fr s 0xdf0 n vs) (q : CertClockCall s t a 0xdf5)
    (edge : env.syscall a b) (reply : Clock.Response a b value) :
    ∃ u, Initialized env s a b u n vs value ∧ KeptWalk (stackPtr s).toNat (stackPtr s).toNat b u := by
  obtain ⟨v,back,protectedPart,stable,steps⟩ := HighMain.BootTime.backTypedDepth (zone := SiteScope.noFill)
    (env := env) q p edge reply
  have rest : KeptWalk (stackPtr s).toNat (stackPtr s).toNat b v := ⟨protectedPart,stable,steps⟩
  have f := back.frame
  obtain ⟨u,pu,dl,err,k⟩ := safeDeadline ⟨f.mapped,f.ready,f.wide,f.rip⟩
  have su : stackPtr u = stackPtr v := k 4 (by decide)
  have walk := rest.join ((KeptWalk.reads pu).raise (Nat.le_of_eq (congrArg BitVec.toNat back.sp)))
  refine ⟨u,⟨back.path.append pu.walk.forget,walk.walk,
    ⟨pu.mapped,pu.wide,pu.ready,pu.ip,f.bank.same su pu.mem⟩,su.trans back.sp,
    back.delta.then (.still pu.mem),?_,err,?_,?_,?_⟩,walk⟩
  · rw [dl,back.answer,back.saved 3 (by decide)]
  · exact (k 14 (by decide)).trans (back.saved 14 (by decide))
  · exact (k 15 (by decide)).trans (back.saved 15 (by decide))
  · exact (k 13 (by decide)).trans (back.saved 13 (by decide))

theorem Input.safeFirst (h : Input root vs)
    (space : Launch.Machine.srcEnd + 328 ≤ (stackPtr root).toNat) :
    ∃ s t a, Start root s 36 vs ∧ CertClockCall s t a 0xdf5 ∧ KeptWalk (receiveTop root) (stackPtr root).toNat root a ∧
      Binary.Change root a floor (stackPtr root).toNat := by
  obtain ⟨s,head,w⟩ := safeStart (n := 36) h.frame (by omega)
  have depth := head.depth
  obtain ⟨t,a,c,w'⟩ := safeInitialSample (n := 30) head.frame (by omega)
  exact ⟨s,t,a,head,c,(w.join ((w'.mono (by omega)).raise (by omega))).mono (Nat.le_max_left _ _),
    head.delta.then (c.delta.expand c.room (by omega))⟩

theorem Input.safeLoop (h : Input root vs)
    (head : Start root s 36 vs) (c : CertClockCall s t a 0xdf5)
    (edge : env.syscall a b) (reply : Clock.Response a b value)
    (reach : Reach cfg z) (net : NetworkAt root cfg z p) :
    ∃ u, KeptWalk (receiveTop root) (stackPtr root).toNat b u ∧ Initialized env s a b u 36 (savedWords root vs) value ∧
      Binary.Change root u floor (stackPtr root).toNat ∧
      Loop root u 0xe06 vs ∧ NetworkAt u cfg z p := by
  obtain ⟨u,init,w⟩ := safeInitialized (env := env) head.frame c edge reply
  have depth := head.depth
  have d := head.delta.then (init.delta.expand c.room (by omega))
  have ptr := init.dst.trans head.buf
  have cap := init.cap.trans head.cap
  refine ⟨u,(w.mono (by unfold receiveTop; omega)).raise (by omega),init,d,⟨init.frame,by rw [init.sp]; exact depth,init.saved.trans head.r13,
    ?_,?_,?_,ptr,cap⟩,net.above reach d (by decide)⟩
  · rw [ptr,cap]
    exact h.buf.move d
  · rw [ptr]
    exact h.low
  · rw [Apart,init.sp,ptr,cap]
    have apart := h.away
    simp only [savedWords,List.length_cons]
    omega

theorem Loop.safeTimeout (h : Loop root s 0xe43 vs)
    (reach : Reach cfg z) (net : NetworkAt s cfg z p) :
    ∃ t, KeptWalk 0x100060130 (stackPtr s).toNat s t ∧ Loop root t 0xeda vs ∧ NetworkAt t cfg z p ∧
      memLoad t.external Global.state 32 = memLoad s.external Global.state 32 ∧
      gpr t 3 = gpr s 3 ∧ Output root s t := by
  obtain ⟨t,w,pt,d,_,g⟩ := safeExpired (Bio.atFrame h.frame) (net.access.write (by decide))
  have sp : stackPtr t = stackPtr s := by change gpr t 4 = _; rw [g]; rfl
  have f : Fr t 0xeda 36 (savedWords root vs) :=
    ⟨pt.mapped,pt.wide,pt.ready,pt.ip,h.frame.bank.next sp d
      (Nat.le_trans (by decide) h.frame.bank.free.low)⟩
  obtain ⟨nt,eq⟩ := net.netErr reach d
  exact ⟨t,w,h.move f sp d (by rw [g]; rfl) (by rw [g]; rfl) (by rw [g]; rfl),
    nt,eq,by rw [g]; rfl,Writes.network d (by decide)⟩

theorem Loop.safeTick (h : Loop root s 0xe39 vs)
    (reach : Reach cfg z) (net : NetworkAt s cfg z p)
    (c : CertClockCall s t a 0xe3e) (edge : env.syscall a b) (reply : Clock.Response a b value) :
    ∃ u, KeptWalk (receiveTop root) (stackPtr s).toNat b u ∧ NetworkAt u cfg z p ∧
      memLoad u.external Global.state 32 = memLoad s.external Global.state 32 ∧
      gpr u 3 = gpr s 3 ∧ Output root s u ∧
      ((Loop root u 0xe06 vs ∧ receivePointers u = receivePointers s ∧ value.ns.toNat < (gpr s 12).toNat) ∨
        (Loop root u 0xeda vs ∧ (gpr s 12).toNat ≤ value.ns.toNat)) := by
  obtain ⟨v,back,protectedPart,stable,steps⟩ := HighMain.BootTime.backTypedDepth (zone := SiteScope.noFill)
    (env := env) c h.frame edge reply
  have wide : (stackPtr s).toNat ≤ receiveTop root := by
    have := h.depth
    unfold receiveTop
    omega
  have rest : KeptWalk (receiveTop root) (stackPtr s).toNat b v := ⟨protectedPart,stable.mono wide,steps⟩
  have next := h.move back.frame back.sp back.delta
    (back.saved 13 (by decide)) (back.saved 14 (by decide)) (back.saved 15 (by decide))
  have nv := net.above reach back.delta (Nat.le_trans (by decide) c.room)
  have same := SameTransport.above back.delta (Nat.le_trans (by decide) c.room)
  obtain ⟨w,path,g⟩ := safeAfterClock (Bio.atFrame back.frame)
  rw [back.answer,back.saved 12 (by decide)] at path
  have sp : stackPtr w = stackPtr v := congrFun g 4
  have keep : Keep v w [0,3] := fun i _ => congrFun g i
  have state : memLoad w.external Global.state 32 = memLoad s.external Global.state 32 := by
    rw [path.mem]
    exact same.load _ _ (by decide)
  have bx := (congrFun g 3).trans (back.saved 3 (by decide))
  have nw := nv.same reach path.mem
  have d := h.depth
  have writes : Output root s w :=
    (Writes.stack back.delta (by omega) (by omega)).join (.same path.mem)
  split at path
  · rename_i early
    have run := next.readOnly (Bio.afterFrame back.frame path.toProtectedPath.pollPath sp) path.mem keep
    have held : receivePointers w = receivePointers s :=
      (pointersSame (s := v) (t := w) path.mem).trans (pointersAbove back.delta (Nat.le_trans (by decide) c.room))
    exact ⟨w,rest.join ((KeptWalk.reads path).raise (Nat.le_of_eq (congrArg BitVec.toNat back.sp))),nw,state,bx,writes,.inl ⟨run,held,early⟩⟩
  · rename_i late
    have run := next.readOnly (Bio.afterFrame back.frame path.toProtectedPath.pollPath sp) path.mem keep
    obtain ⟨u,wu,out,nu,state',bx',more⟩ := run.safeTimeout reach nw
    have hi : 0x100060130 ≤ receiveTop root :=
      Nat.le_trans (Nat.le_trans (by decide : 0x100060130 ≤ floor) h.frame.bank.free.low) wide
    exact ⟨u,rest.join (((KeptWalk.reads path).follow (wu.mono hi) sp).raise
      (Nat.le_of_eq (congrArg BitVec.toNat back.sp))),nu,state'.trans state,bx'.trans bx,writes.join more,
      .inr ⟨out,Nat.le_of_not_lt late⟩⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
