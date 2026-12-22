import Harness.Proofs.HighLinesProgress
import Harness.Proofs.HighLinesTakeEnd

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighLines
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Http Http.Cpu
open ServiceElf.Ops
open Secure (Point Delta ReadDelta globalEnd)

variable {strict : Bool} {A : Journal} {n : Nat} {z : Socket} {s t u : Slot.CPU}
  {ra : Word} {xs ys : Bytes}

theorem pushedSame {i j d : Nat} {vs : List Word} {v : Word}
    (p : Point s i (d+1) vs) (call : Pushed s t j v) : SameTransport s t := by
  have ch := Binary.store call.mem (Nat.le_trans p.bank.room.low MemoryLayout.limit_le)
  rw [← call.sp] at ch
  exact .above ch (Nat.le_trans (by decide) (p.push call).1.top)

theorem pushWalk {i j d : Nat} {vs : List Word} {v : Word}
    (p : Point s i (d+1) vs) (call : Pushed s t j v) (edge : CertStep s t)
    (off : ProtectedOffset j := by decide) : ProtectedWalk s t := by
  have ch := Binary.store call.mem (Nat.le_trans p.bank.room.low MemoryLayout.limit_le)
  rw [← call.sp] at ch
  exact stackStep edge call.rip ch (p.push call).1.top off

theorem unchanged (h : t.external = s.external) : SameTransport s t :=
  fun _ _ => by rw [h]

structure Refilled (s t : Slot.CPU) (ra : Word) (xs : Bytes) : Prop where
  here : Saved t (if xs = [] then 0x239a else 0x237c) 0 [ra]
  sp : stackPtr t = stackPtr s
  kept : Kept s t
  delta : ReadDelta s t (stackPtr s).toNat
  bytes : Resident t.external inBuf xs
  size : xs.length ≤ 16384
  count : xs ≠ [] → (dword t 0).toNat = xs.length
  error : gpr t 1 = 0xffffffff
  flags : Secure.SameFlags s t

theorem returnedCount (r : AppRead.Result s t xs) :
    (badCount (dword t 0) ↔ xs = []) ∧ (xs ≠ [] → (dword t 0).toNat = xs.length) := by
  have n := r.answer
  have bound := r.bound
  rw [dword,n]
  by_cases empty : xs = []
  · rw [ite_eq_left empty,empty]
    decide
  rw [ite_eq_right empty]
  have count : ((BitVec.ofNat 64 xs.length).setWidth 32).toNat = xs.length := by
    rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [badCount,count,← List.length_eq_zero_iff]
  omega

theorem Refilled.effect (h : Refilled s t ra xs) :
    InputDelta s t metaPtr.toNat (stackPtr s).toNat :=
  ⟨h.delta.change,fun a l r => h.delta.keep a
    (.inl ⟨Nat.le_trans (by decide) l,r⟩),.read h.delta,h.flags⟩

theorem refill (o : Observation A) (read : ReadAtDepth A strict) (visit : A.visit n z s)
    (can : A.ready z s) (p : Point s 0x2353 13 [ra]) (deep : Room strict s 5232) (space : BlockSpace s) :
    A.cut n ∨ ∃ m y t xs, n < m ∧ A.visit m y t ∧ (xs ≠ [] → A.ready y t) ∧ y.prior = z.prior ∧
      A.span n m [xs] ∧ Refilled s t ra xs := by
  obtain ⟨a,push⟩ := (p.here.site (pinned2353 p.wide)).pushReg p.bank.room
    0x2354 5 1 (op2353 p.wide).step (op2353 p.wide).writes rfl rfl rfl
  obtain ⟨pa,da,fa,la⟩ := p.push push
  obtain ⟨b,pb,gb⟩ := (ProtectedPath.start pa.here).edit (op := op2354 p.wide) 0x2357 5 (gpr a 4)
    (pinned2354 p.wide) pa.rip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op2357 p.wide) 0x235e 7 inBuf
    (pinned2357 p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op235e p.wide) 0x2363 6 16384
    (pinned235e p.wide) pc.ip rfl rfl
  have sp : stackPtr d = stackPtr a := by change gpr d 4 = _; rw [gd,gc,gb]; rfl
  have q := pa.after (.same pd.mem) pd.ready pd.ip sp
  obtain ⟨e,call⟩ := q.here.call q.bank.room 0x178d 0x2368 0xfffff425
    (pinned2363 p.wide) rfl rfl (by decide)
  obtain ⟨pe,de,fe,le⟩ := q.push call
  have entry : Point e 0x178d 11 [pcAt 0x2368] :=
    ⟨⟨pe.mapped,pe.wide,pe.ready,pe.rip,pe.bank.free,pe.bank.used.1,pe.bank.top,trivial⟩,
      pe.high,pe.acc⟩
  rw [sp] at le de
  have ch := (da.join (.same pd.mem)).join (de.widen (by omega))
  have head := CertStep.ofStep p.here (op2353 p.wide) ⟨p.rip,p.bank.room⟩
    (pinned2353 p.wide) (by decide) (by rw [push.rip]; decide) push.step
  have last := CertStep.ofStep q.here (op2363 p.wide) ⟨q.rip,q.bank.room⟩
    (pinned2363 p.wide) (by decide) (by rw [call.rip]; decide) call.step
  have walk := ((pushWalk p push head).join pd.safe).join (pushWalk q call last)
  have same := ((pushedSame p push).trans (unchanged pd.mem)).trans (pushedSame q call)
  rcases o.run visit walk (by rw [entry.rip]; exact A.refill) same with cut | ⟨i,ni,vi,aSpan,_⟩
  · exact .inl cut
  rcases read vi (A.keep can same) entry (roomDown (e := 5216) deep (by omega))
    (by rw [call.keep 7 (by decide),gd,gc]; rfl) (by rw [call.keep 6 (by decide),gd]; rfl)
    (space.block.move ch.change) with cut | ⟨j,y,f,bs,ij,vj,resume,prior,bSpan,r⟩
  · exact .inl (A.extend aSpan cut)
  have prefixSpan := A.prepend aSpan bSpan
  have safe : (stackPtr e).toNat ≤ (stackPtr e+8).toNat := by
    rw [BitVec.toNat_add_of_lt] <;>
      simp only [show (8 : Word).toNat = 8 by rfl] <;> have := (stackPtr s).isLt <;> omega
  have frame : Saved f 0x2368 0 [gpr s 5,ra] :=
    ⟨pe.toFrame.next r.delta.change (by decide),pe.wide,r.ready,r.rip,
      pe.bank.pop r.sp r.delta.change safe⟩
  obtain ⟨t,pt,bank,st,bp,err,keep⟩ := Http.Cpu.HighLinesMachine.takeGuard frame
  obtain ⟨test,num⟩ := returnedCount r
  simp only [test] at pt
  have dest : A.dest t.RIP := by
    rw [pt.ip]
    split <;> exact A.localPC _ (by decide) (by decide)
  rcases o.run vj pt.safe dest (unchanged pt.mem) with cut | ⟨m,jm,vm,cSpan,_⟩
  · exact .inl (A.extend prefixSpan cut)
  refine .inr ⟨m,y,t,bs,by omega,vm,fun nz => A.keep (resume nz) (unchanged pt.mem),
    prior,A.append prefixSpan cSpan,
    ⟨pt.mapped,pt.wide,pt.ready,pt.ip,bank⟩,?_,?_,
    (ch.forRead.join (r.delta.widen (by omega))).join (Delta.same pt.mem).forRead,
    by rw [pt.mem]; exact r.bytes,r.bound,?_,err,
    (((fa.then (Secure.flags_same pd.mem)).then fe).then r.flags).then (Secure.flags_same pt.mem)⟩
  · rw [st,r.sp,call.sp,pushAddr,BitVec.sub_add_cancel,sp,push.sp,pushAddr,BitVec.sub_add_cancel]
  · intro j hj
    by_cases eq : j = 5
    · subst j; exact bp
    have off := (show ∀ j ∈ preserved, j ≠ 5 → j ∉ ([1,2,4,5] : List Reg) ∧
      j ∉ ([4] : List Reg) ∧ j ≠ 6 ∧ j ≠ 7 by decide) j hj eq
    rw [keep j off.1,r.kept j hj,call.keep j off.2.1,gd,gc,gb,
      setReg,ite_eq_right off.2.2.1,setReg,ite_eq_right off.2.2.2,setReg,
      ite_eq_right eq,push.keep j off.2.1]
  · intro nz
    rw [dword,keep 0 (by decide)]
    exact num nz

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighLines
