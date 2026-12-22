import Harness.Proofs.ProcessTransportHighSysPipe

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] knownAt

variable {r : KernelRun} {k start j l t : Nat} {s u b : Slot.CPU} {p : Code.Port}
  {ptr : BitVec 64} {bs : Bytes}

private theorem withRegisters {σ : Type} (u : X86.State σ) (g : Vector (BitVec 64) 32) :
    ∃ b : X86.State σ, b.GPR = g ∧ b.RIP = u.RIP ∧ b.RFLAGS = u.RFLAGS ∧
      b.ZMM = u.ZMM ∧ b.MXCSR = u.MXCSR ∧ b.external = u.external ∧
      fixedPart b = fixedPart u :=
  ⟨{ u with GPR := g },rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private def registers (s u : Slot.CPU) : Vector (BitVec 64) 32 :=
  Vector.ofFn fun i : Fin 32 => if i.val < 16 then u.GPR[i.val] else s.GPR[i.val]

private theorem kept (before : Boundary r j s) (after : Boundary r l u)
    (regs : ProcessView.Registers r.state j l) (eq : b.GPR = registers s u) :
    Keep s b [0,1,11] := by
  intro i miss
  change (b.GPR[i.toNat]).setWidth 64 = (s.GPR[i.toNat]).setWidth 64
  rw [eq]
  by_cases lo : i.toNat < 16
  · have nz : i.toNat ≠ 0 := fun e => miss (by rw [show i = 0 from BitVec.eq_of_toNat_eq e]; simp)
    have nc : i.toNat ≠ 1 := fun e => miss (by rw [show i = 1 from BitVec.eq_of_toNat_eq e]; simp)
    have ne : i.toNat ≠ 11 := fun e => miss (by rw [show i = 11 from BitVec.eq_of_toNat_eq e]; simp)
    simp only [registers,Vector.getElem_ofFn,ite_eq_left lo]
    rw [after.agree.regs.gpr ⟨i.toNat,lo⟩,before.agree.regs.gpr ⟨i.toNat,lo⟩,
      regs.gpr _ lo nz,ite_eq_right nc,ite_eq_right ne]
  · simp only [registers,Vector.getElem_ofFn,ite_eq_right lo]

private theorem restoreGuest {lo hi : Nat} (before : Boundary r j s) (after : Boundary r l u)
    (regs : ProcessView.Registers r.state j l) (ready : ReadyToStep u)
    (ip : u.RIP = s.RIP + 2) (ch : Binary.Change s u lo hi) :
    ∃ b, Boundary r l b ∧ ReadyToStep b ∧ b.RIP = s.RIP + 2 ∧
      Keep s b [0,1,11] ∧ Binary.Change s b lo hi := by
  obtain ⟨b,gprEq,rip,flags,zmm,mxcsr,mem,fixed⟩ := withRegisters u (registers s u)
  refine ⟨b,?_,ready.of_fixedPart fixed mem,rip.trans ip,kept before after regs gprEq,
    ch.then (.still mem)⟩
  refine ⟨after.user,after.clear,after.root,after.mapped,?_⟩
  rw [rip]
  refine ⟨⟨rip.trans after.agree.regs.rip,?_,?_,?_,mxcsr.trans after.agree.regs.mxcsr⟩,?_⟩
  · intro i
    simp only [gprEq,registers,Vector.getElem_ofFn,ite_eq_left i.isLt]
    exact after.agree.regs.gpr i
  · rw [flags]
    exact after.agree.regs.flags
  · rw [zmm]
    exact after.agree.regs.xmm
  · rw [mem]
    exact after.agree.bytes

theorem resident (here : Boundary r j s) (span : Window.Span Slot.pages ptr.toNat bs.length)
    (bytes : BytesAt (r.state j) 0 ptr.toNat bs) : Resident s.external ptr bs := by
  intro i hi
  obtain ⟨_,_,mapped,val⟩ := bytes i hi
  have addr : BitVec.ofNat 64 (ptr.toNat+i) = bump ptr i := by
    rw [BitVec.ofNat_add,BitVec.ofNat_toNat]
    rfl
  have eq := here.agree.bytes _ (span i hi)
  rw [addr,Slot.ProcessLaunch.userByteAddress_unique (here.mapped _ (span i hi)) mapped] at eq
  exact eq.trans val

private theorem mapped (req : Request p s)
    (ch : Binary.Change s b (gpr s 6).toNat
      ((gpr s 6).toNat + (deposit s bs).length)) : Mapped ServiceElf.image b := by
  have safe : Binary.Change s b Launch.Machine.textEnd
      ((gpr s 6).toNat + (deposit s bs).length) := by
    by_cases h : p.fd = 0
    · exact ch.expand (req.text h) (Nat.le_refl _)
    · refine ⟨ch.rights,fun x _ => ch.other x ?_⟩
      rw [deposit,req.number,ite_eq_right h,List.length_nil]
      omega
  exact safe.mapped req.site.mapped (by rw [ServiceElf.address,ServiceElf.width]; decide) (by decide)

theorem Request.returned (req : Request p s) (hor : Horizon r k t)
    (first : FirstUser r.state k) (view : ViewAt r k t)
    (lo : k ≤ start) (hi : l ≤ t) (hist : History r k start)
    (retry : Retries r start j s) (entry : Entered r j t s) (ret : Resumed r j l) :
    ∃ b bs, Returned r k start t l p s b bs := by
  have ord := ret.next.order
  have le := retry.order
  have before := retry.here
  have prev := retry.history hist
  have num := req.numberAt before
  have normal := ret.restore.resolve_right fun bad =>
    (show p.fd.toNat ≠ 23 by cases p <;> decide) (num.symm.trans bad.1)
  obtain ⟨bs,rc⟩ := req.receipt hor first view (by omega) hi prev before entry ret
  have live : BoundaryBacked 0 (r.state l) :=
    view.backed 0 l (by omega) (by omega) ret.next.stop
  have area : Window.Span Slot.pages (gpr s 6).toNat bs.length :=
    fun i lt => req.span i (Nat.lt_of_lt_of_le lt rc.length)
  have span : Window.Span Slot.pages (gpr s 6).toNat (deposit s bs).length := by
    unfold deposit
    split
    · exact area
    · intro i hi
      exact (Nat.not_lt_zero i hi).elim
  obtain ⟨u,back⟩ := resumeSlot before.agree req.site.ready before.mapped live
    normal.1 normal.2.1 rc.frame span (fun _ h => h)
  have next := ret.boundary view (by omega) hi back
  obtain ⟨b,after,ready,ip,saved,ch⟩ := restoreGuest before next normal.1 back.ready
    (back.ip.trans entry.pc) back.delta
  have ans : gpr b 0 = (r.state l).cpu.GPR[0] := after.agree.regs.gpr ⟨0,by decide⟩
  have code := mapped req ch
  have size : bs.length = copied s (gpr b 0) := by rw [ans]; exact rc.size
  refine ⟨b,bs,by omega,hi,req.continueHistory before prev ret,after,⟨j,retry,entry,ret⟩,
    ⟨code,ready,req.site.wide,?_⟩,⟨⟨j,l,by omega,hi,before,entry.call,ret.next,after⟩,
      ⟨ready,ip,rfl,saved,?_,?_⟩,code,size,?_⟩,ans⟩
  · rw [ip,req.site.ip]
    cases p <;> rfl
  · rw [← size]
    by_cases h : gpr s 0 = 0
    · simpa only [deposit,ite_eq_left h] using ch
    · simpa only [deposit,ite_eq_right h,List.length_nil] using ch
  · intro read
    have bytes := resident after span rc.read
    rw [deposit,ite_eq_left read] at bytes
    rw [← size,List.take_length]
    exact bytes
  · exact fun wr => resident before area (rc.sent wr)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighSys
