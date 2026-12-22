import Harness.Proofs.HighLinesRefill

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

theorem ByteReturn.earlier {byte : Option UInt8} (h : ByteReturn t u ra xs byte ys)
    (mem : t.external = s.external) (sp : stackPtr t = stackPtr s)
    (kept : Kept s t) : ByteReturn s u ra xs byte ys := by
  have d := h.delta
  rw [sp] at d
  exact ⟨h.model,h.ready,h.rip,by rw [h.sp,sp],thenKept kept h.kept,
    (InputDelta.refl mem).join d,h.ahead,h.result⟩

theorem consumeRefill (o : Observation A) (read : ReadAtDepth A strict) (v : A.visit n z s)
    (can : A.ready z s) (p : Point s 0x2353 13 [ra]) (deep : Room strict s 5232)
    (limit : ra.toNat < memoryLimit Slot.Mem)
    (safe : SafeReturn ra) (dest : A.dest ra) (space : BlockSpace s) :
    A.cut n ∨ ∃ m y u byte rest bs, n < m ∧ A.visit m y u ∧ ([] ∉ bs → A.ready y u) ∧ y.prior = z.prior ∧
      ByteReturn s u ra [] byte rest ∧ A.span n m bs ∧ (byte.isSome → [] ∉ bs) ∧
      ∀ more metadata, Http.take ⟨[],bs ++ more,metadata⟩ =
        byte.map fun x => (x, (⟨rest,more,metadata⟩ : Http.Input)) := by
  rcases refill o read v can p deep space with cut | ⟨i,y,a,bs,lt,vi,resume,prior,span,h⟩
  · exact .inl cut
  cases bs with
  | nil =>
    have q : Saved a 0x239a 0 [ra] := h.here
    obtain ⟨t,r⟩ := Http.Cpu.HighLinesMachine.takeEnd q limit safe
    rcases o.back vi r.path (by rw [r.rip]; exact dest) (unchanged r.mem) with
      cut | ⟨m,le,vm,tail,_⟩
    · exact .inl (A.extend span cut)
    refine .inr ⟨m,y,t,none,[],[[]],by omega,vm,fun nz => (nz (by simp)).elim,prior,
      ⟨⟨[[]],fun _ _ => rfl⟩,r.ready,r.rip,by rw [r.sp,h.sp],thenKept h.kept r.kept,
        h.effect.join (.refl r.mem),fun _ eq => by contradiction,?_⟩,
      A.append span tail,by simp,fun _ _ => rfl⟩
    rw [r.result,dword,h.error]; rfl
  | cons c xs =>
    have q : Saved a 0x237c 0 [ra] := h.here
    have spaceA := space.move h.delta.change
    obtain ⟨b,pb,walk,ch,sp,kept,tail⟩ :=
      Http.Cpu.HighLinesMachine.resetCursor q spaceA (h.count (by simp)) h.size h.bytes
    obtain ⟨t,r⟩ := Http.Cpu.HighLinesMachine.emitReturn pb limit safe (ch.write spaceA.writeAt) tail
    have d := h.effect.join (.localStore ch (by decide) (by decide)
      (Nat.le_trans (by decide : endPtr.toNat+4 ≤ globalEnd) p.top))
    have size : xs.length < 16384 := h.size
    have same := (SameTransport.above ch (by decide)).trans (.above r.change (by decide))
    rcases o.back vi (r.path.before walk) (by rw [r.rip]; exact dest) same with
      cut | ⟨m,le,vm,last,_⟩
    · exact .inl (A.extend span cut)
    have model : ∀ more metadata, Http.take ⟨[],[c::xs] ++ more,metadata⟩ =
        some (c, (⟨xs,more,metadata⟩ : Http.Input)) := by
      intro more metadata
      simp only [Http.take,List.singleton_append,ite_eq_left size]
    exact .inr ⟨m,y,t,some c,xs,[c::xs],by omega,vm,
      fun _ => A.keep (resume (by simp)) same,prior,
      ⟨⟨[c::xs],model⟩,r.ready,r.rip,by rw [r.sp,sp,h.sp],thenKept (thenKept h.kept kept) r.kept,
        d.join (.localStore r.change (by decide) (by decide)
          (Nat.le_trans (by decide : atPtr.toNat+4 ≤ globalEnd) p.top)),fun _ _ => r.pending,r.result⟩,
      A.append span last,by simp,model⟩

theorem takeObserved (o : Observation A) (read : ReadAtDepth A strict) : TakeAtDepth A strict := by
  intro n z s ra xs v can p deep limit safe dest space r
  obtain ⟨a,path,regs⟩ := Http.Cpu.HighLinesMachine.takeStart p.here space r
  have sp : stackPtr a = stackPtr s := by change gpr a 4 = _; rw [regs]; rfl
  have kept : Kept s a := by
    intro j hj
    rw [regs,setReg,ite_eq_right ((show ∀ j ∈ preserved, j ≠ 0 by decide) _ hj)]
  have d : Binary.Change s a 0 0 := .still path.mem
  have q := p.after (.same path.mem) path.ready path.ip sp
  have here : A.dest a.RIP := by
    rw [path.ip]
    split <;> exact A.localPC _ (by decide) (by decide)
  have move : s.RIP ≠ a.RIP := by rw [p.rip,path.ip]; split <;> decide
  rcases o.move v path.safe here (unchanged path.mem) move with cut | ⟨i,ni,vi,span⟩
  · exact .inl cut
  cases xs with
  | nil =>
    rcases consumeRefill o read vi (A.keep can (unchanged path.mem)) q (roomEq deep sp) limit safe dest (space.move d) with
      cut | ⟨m,y,t,byte,rest,bs,lt,vm,resume,prior,h,tail,clean,model⟩
    · exact .inl (A.extend span cut)
    exact .inr ⟨m,y,t,byte,rest,bs,by omega,vm,resume,prior,
      h.earlier path.mem sp kept,A.prepend span tail,clean,model⟩
  | cons c xs =>
    have frame : Saved a 0x2384 13 [ra] := q.toFrame
    have ready : InputTail a (dword a 0) (c::xs) := by
      have eq : dword a 0 = Http.Cpu.current s := by
        rw [dword,regs]
        exact Http.Cpu.low32 _
      rw [eq]; exact r.same path.mem
    obtain ⟨t,h⟩ := Http.Cpu.HighLinesMachine.emitReturn frame limit safe (d.write space.writeAt) ready
    rcases o.back vi h.path (by rw [h.rip]; exact dest) (.above h.change (by decide)) with
      cut | ⟨m,le,vm,tail,_⟩
    · exact .inl (A.extend span cut)
    have high := Nat.le_trans (by decide : atPtr.toNat+4 ≤ globalEnd) q.top
    have back : ByteReturn a t ra (c::xs) (some c) xs :=
      ⟨⟨[],fun _ _ => rfl⟩,h.ready,h.rip,h.sp,h.kept,.localStore h.change (by decide)
        (by decide) high,fun _ _ => h.pending,h.result⟩
    exact .inr ⟨m,z,t,some c,xs,[],by omega,vm,
      fun _ => A.keep (A.keep can (unchanged path.mem)) (.above h.change (by decide)),rfl,
      back.earlier path.mem sp kept,A.append span tail,by simp,fun _ _ => rfl⟩

theorem takeTrace (o : Ordinary A) (read : ReadTrace A) : TakeTrace A := by
  intro n z s ra xs v can p
  have sub : ReadAtDepth A false := by
    intro j y t entry canRead point _
    exact read entry canRead point
  exact takeObserved (Or.inl o) sub v can p trivial

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighLines
