import Harness.Proofs.ServiceWallTimeDriver

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline (WireFromTls mbedCode)
open _root_.Harness.Proofs.Headline.Transport (Socket)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {ρ : KernelRun} {k n cut top : Nat} {s : Slot.CPU}
    {cfg : FilterConfig} {z : Socket}

theorem WallTimeCall.ofNull (point : Point s 0xf8e 7 [stackTop s])
    (caller : mbedCode (stackTop s) ∨ stackTop s = pcAt 0x1362)
    (upper : (stackPtr s).toNat ≤ top) (null : gpr s 7 = 0) : WallTimeCall s top :=
  ⟨point,caller,upper,fun ne => (ne null).elim,fun ne => (ne null).elim⟩

namespace WallTime

private theorem number (p : At s 0x1299) :
    ∃ t, ProtectedPath s t 0x12a6 ∧ stackPtr t = stackPtr s ∧
      gpr t 0 = 32 ∧ gpr t 7 = 0 ∧ gpr t 6 = gpr s 7 ∧ Keep s t [5,6,7,0] := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start p).edit (op := op1299 p.wide) 0x129c 5 (gpr s 4)
    (pinned1299 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op129c p.wide) 0x129f 6 (gpr a 7)
    (pinned129c p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op129f p.wide) 0x12a4 0 32
    (pinned129f p.wide) pb.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pc.edit (op := op12a4 p.wide) 0x12a6 7
    ((dword c 7 ^^^ dword c 7).setWidth 64) (pinned12a4 p.wide) pc.ip rfl rfl
  refine ⟨t,pt,?_,by rw [gt,gc]; rfl,by rw [gt,BitVec.xor_self]; rfl,
    by rw [gt,gc,gb,ga]; rfl,?_⟩
  · change gpr t 4 = _
    rw [gt,gc,gb,ga]; rfl
  · intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [gt,gc,gb,ga]
    simp only [setReg,free.1,free.2.1,free.2.2.1,free.2.2.2,ite_false]

theorem call (dvr : Driver ρ k cut) (h : dvr.link n s)
    (p : Point s 0xfa3 2 []) (ptr : gpr s 7 = stackPtr s)
    (w₁ : DataWritable s (stackPtr s) 8) (w₂ : DataWritable s (stackPtr s + 8) 8) :
    dvr.stop ∨ ∃ m t value, n < m ∧ dvr.link m t ∧
      dvr.span n m ∧ At t 0xfa8 ∧ stackPtr t = stackPtr s ∧ Kept s t ∧
      Binary.Change s t ((stackPtr s).toNat-16) ((stackPtr s).toNat+16) ∧
      Clock.Sampled (stackPtr s) t value ∧
      ∃ a b, Mixed (physicalEnv ρ k cut) s t [.syscall a b] ∧ Wall.Response a b value := by
  obtain ⟨x,cx⟩ := p.here.call p.bank.room 0x1298 0xfa8 0x2f0
    (pinnedfa3 p.wide) rfl rfl (by decide)
  obtain ⟨px,dx,_⟩ := Clock.pushedFrame p.toFrame cx
  obtain ⟨y,cy⟩ := (px.site (c := ⟨0x1298,[0x55]⟩) (pinned1298 p.wide)).pushReg px.bank.room
    0x1299 5 1 (op1298 p.wide).step (op1298 p.wide).writes rfl rfl rfl
  obtain ⟨py,dy,_⟩ := Clock.pushedFrame px cy
  obtain ⟨a,pa,sa,nr,_,buf,ka⟩ := number ⟨py.mapped,py.ready,py.wide,py.rip⟩
  have addr : gpr a 6 = stackPtr s := by
    rw [buf,cy.keep 7 (by decide),cx.keep 7 (by decide),ptr]
  have lenx : (stackPtr x).toNat + 8 = (stackPtr s).toNat := dx.rsp
  have leny : (stackPtr y).toNat + 8 = (stackPtr x).toNat := dy.rsp
  have mx := Binary.store cx.mem (Nat.le_trans p.bank.room.low MemoryLayout.limit_le)
  have my := Binary.store cy.mem (Nat.le_trans px.bank.room.low MemoryLayout.limit_le)
  rw [← cx.sp] at mx
  rw [← cy.sp] at my
  have ca : Binary.Change s a ((stackPtr s).toNat-16) (stackPtr s).toNat := by
    exact ((mx.expand (by omega) (by change (stackPtr x).toNat + 8 ≤ _; omega)).then
      (my.expand (by omega) (by change (stackPtr y).toNat + 8 ≤ _; omega))).then (.still pa.mem)
  have hx : At x 0x1298 := ⟨px.mapped,px.ready,px.wide,px.rip⟩
  have ex := CertStep.ofStep p.here (opfa3 p.wide) ⟨p.rip,p.bank.room⟩
    (pinnedfa3 p.wide) (by decide) (by rw [cx.rip]; decide) cx.step
  have ey := CertStep.ofStep hx (op1298 p.wide) ⟨px.rip,px.bank.room⟩
    (pinned1298 p.wide) (by decide) (by rw [cy.rip]; decide) cy.step
  have high := p.high
  have first := ProtectedWalk.one ex (stack mx (by omega)) (target px.rip)
  have second := ProtectedWalk.one ey (stack my (by omega)) (target py.rip)
  have before := first.join (second.join pa.safe)
  rcases dvr.walk h before.walk (fun _ => before) (by rw [p.rip]; decide)
      (by rw [pa.ip]; exact dvr.low 0x12a6 (by decide)) with done | ⟨i,le,ha,q₁⟩
  · exact .inl done
  rcases dvr.clock ha pa.toAt nr (by rw [addr]; exact p.top)
      (by rw [addr]; exact ca.write w₁)
      (by rw [addr]; exact ca.write w₂) with done | ⟨j,b,value,lt,hb,edge,r,q₂⟩
  · exact .inl done
  have cb := r.changed
  rw [addr] at cb
  have bank := py.bank.same sa pa.mem
  have pb : Launch.Machine.Frame b 0x12a8 0 [gpr s 5,pcAt 0xfa8] := by
    rw [cx.keep 5 (by decide)] at bank
    have high := p.top
    have extend : Launch.Machine.Frame a 0x12a6 0 [gpr s 5,pcAt 0xfa8] :=
      ⟨pa.mapped,p.wide,pa.ready,pa.ip,bank⟩
    refine ⟨extend.next cb (Nat.le_trans (by decide) high),p.wide,r.ready,r.ip,?_⟩
    refine ⟨by rw [r.sp]; exact bank.free.move cb,?_⟩
    rw [r.sp]
    exact Mover.upperBelow cb bank.used (by rw [sa]; change (stackPtr y).toNat + 16 ≤ _; omega)
  obtain ⟨c,pc,pop⟩ := Launch.Machine.popFrame pb (c := ⟨0x12a8,[0x5d]⟩)
    (pinned12a8 p.wide) 0x12a9 5 1 (op12a8 p.wide).step (op12a8 p.wide).writes rfl rfl rfl
  obtain ⟨t,last⟩ := ret (pc.site (c := ⟨0x12a9,[0xc3]⟩) (pinned12a9 p.wide)) pc.bank.used.1
    (by rw [pc.bank.top]; exact Nat.lt_of_lt_of_le (by decide) p.wide) rfl rfl
  have hbAt : At b 0x12a8 := ⟨pb.mapped,pb.ready,pb.wide,pb.rip⟩
  have hcAt : At c 0x12a9 := ⟨pc.mapped,pc.ready,pc.wide,pc.rip⟩
  have ec := CertStep.ofStep hbAt (op12a8 p.wide) ⟨pb.rip,pb.bank.used.1⟩
    (pinned12a8 p.wide) (by decide) (by rw [pc.rip]; decide) pop.step
  have et := CertStep.ofStep hcAt (op12a9 p.wide)
    ⟨⟨pc.rip,pc.bank.used.1⟩,by rw [pc.bank.top]; exact Nat.lt_of_lt_of_le (by decide) p.wide⟩
    (pinned12a9 p.wide) (by decide) (by rw [last.rip,pc.bank.top]; decide) last.step
  have after := ProtectedWalk.cons ec (unchanged pop.mem) (target pc.rip)
    (.one et (unchanged last.mem) (target (last.rip.trans pc.bank.top)))
  rcases dvr.walk hb after.walk (fun _ => after) (by rw [pb.rip]; decide)
      (by rw [last.rip,pc.bank.top]; exact dvr.low 0xfa8 (by decide)) with done | ⟨m,more,ht,q₃⟩
  · exact .inl done
  have mem := last.mem.trans pop.mem
  have mix : Mixed (physicalEnv ρ k cut) a b [.syscall a b] :=
    .syscall pa.ip pa.ready pa.mapped pinned12a6 edge
  have keep : Keep b t [4,5] := by
    intro j hj
    exact (last.keep j (by simp at hj; simp [hj.1])).trans (pop.keep j hj)
  have map := pc.next (Binary.Change.still (lo := Launch.Machine.textEnd) (hi := 0) last.mem)
    (Nat.le_refl _)
  refine .inr ⟨m,t,value,by omega,ht,dvr.join (dvr.join q₁ q₂) q₃,⟨map,last.ready,p.wide,last.rip.trans pc.bank.top⟩,?_,?_,
    ((ca.expand (Nat.le_refl _) (by omega)).then (cb.expand (by omega) (Nat.le_refl _))).then
      (.still mem),?_,a,b,(mix.prepend before.walk.forget).append after.walk.forget,r⟩
  · rw [last.rsp,pop.rsp,r.sp,sa]; exact congrArg (· + 8) dy.one |>.trans dx.one
  · intro j hj
    by_cases eq : j = 5
    · subst j; rw [last.keep 5 (by decide),pop.set]
    have free : ∀ j ∈ preserved, j ≠ 5 →
        j ∉ ([4,5] : List Reg) ∧ j ∉ ([5,6,7,0] : List Reg) := by decide
    obtain ⟨k₁,k₂⟩ := free j hj eq
    rw [keep j k₁,r.saved j hj,ka j k₂,singleKept cy.keep j hj,singleKept cx.keep j hj]
  · have read := r.sample
    rw [addr] at read
    cases value with
    | error => change (gpr t 0).msb = true; rw [keep 0 (by decide)]; exact read
    | sample sec nsec =>
      rw [Clock.Sampled,keep 0 (by decide),mem]; exact read

end WallTime

end JobChannel.HTTPS.Agent.ServiceElf.Transport
