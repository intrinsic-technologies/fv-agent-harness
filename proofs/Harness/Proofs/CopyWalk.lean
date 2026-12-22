import Harness.Proofs.CopyAlign

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}

open X86Proofs.VM Loop
namespace Transfer
open Startup Startup.Window
variable {u l j pos : Nat} {mem mem' : Ram} {buf : Word}
variable {who : Fin 16} {live : Present}
open _root_.JobChannel.Harness (chunkMax)
open Pipes (Over Static Above)
open JobChannel.HTTPS.Agent.Low.Direct (atOffset atLoop atCheckedPC)
variable {d : Bool} {sp ret hub : Word}
open JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Batch Moved Mapped Place virtualAt stackBelow)
variable {entry : Nat} {src dst : Nat → Word}

open HybridBytes

theorem copyAddress (o : Ordinary r) (h : Reached r k root p)
    (part : Slice p [0x4c,0x89,if d then 0xfe else 0xf6]) :
    Changed r k root (p+3) 6 (reg (stage r k) (userReg d)) := by
  cases d
  · exact fromAddress o h part
  · exact toAddress o h part

private theorem checkFlag (o : Ordinary r) (h : Reached r k root (atOffset d 0x2059c0)) :
    Changed r k root (atCheckedPC d 0x2059c2) 1 (if d then 1 else 0) := by
  cases d
  · exact op6e6c o (p := 0x2059c0) h b2059c0
  · exact requireWrite o (p := 0x205be0) h b205be0

private theorem checkArgs (o : Ordinary r) (h : Reached r k root (atOffset d 0x2059a3))
    (di : reg (stage r k) 7 = Roles.procAddr who)
    (user : reg (stage r k) (userReg d) = buf) :
    Block r k 9 root (atCheckedPC d 0x2059c2) [0,1,6,7,12] ∧
    reg (stage r (k+9)) 12 = Roles.procAddr who ∧
    (reg (stage r (k+9)) 7).setWidth 32 = BitVec.ofNat 32 who.val ∧
    reg (stage r (k+9)) 6 = buf ∧
    (reg (stage r (k+9)) 1).setWidth 32 = (if d then 1 else 0) := by
  obtain ⟨base,idx⟩ := copyTable o h di
  have saved := keepDi o base.dest (by cases d; exact b2059b8; exact b205bd8)
  have id := argIndex o (p := atOffset d 0x2059bb) (rebase saved.dest (by cases d <;> rfl))
    (by cases d; exact b2059bb; exact b205bdb)
  have src := copyAddress (d := d) o (p := atOffset d 0x2059bd) (rebase id.dest (by cases d <;> rfl))
    (by cases d; exact b2059bd; exact b205bdd)
  have flag := checkFlag (d := d) o (rebase src.dest (by cases d <;> rfl))
  refine ⟨⟨(base.still.trans saved.still).trans ((id.still.trans src.still).trans flag.still),
    flag.dest,?_⟩,?_,?_,?_,?_⟩
  · intro j nj
    rw [flag.other j (fun e => nj (by rw [e]; decide)),src.other j (fun e => nj (by rw [e]; decide)),
      id.other j (fun e => nj (by rw [e]; decide)),saved.other j (fun e => nj (by rw [e]; decide)),
      base.kept j (by simp at nj ⊢; exact ⟨nj.1,nj.2.1⟩)]
  · rw [flag.other 12 (by decide),src.other 12 (by decide),id.other 12 (by decide),
      saved.val,base.kept 7 (by decide),di]
  · rw [flag.other 7 (by decide),src.other 7 (by decide),id.val,lo,saved.other 0 (by decide),idx]
    exact (by decide : ∀ j : Fin 16, (((num j.val).setWidth 32).setWidth 64).setWidth 32 =
      BitVec.ofNat 32 j.val) who
  · rw [flag.other 6 (by decide),src.val,id.other _ (by cases d <;> decide),
      saved.other _ (by cases d <;> decide),base.kept _ (by cases d <;> decide),user]
  · rw [flag.val]; cases d <;> rfl

private theorem checkResult {answer : Word} (o : Ordinary r)
    (h : Reached r k root (atCheckedPC d 0x2059c7)) (ax : reg (stage r k) 0 = answer)
    (proc : reg (stage r k) 12 = Roles.procAddr who) :
    Block r k 3 root (if answer = 0 then atCheckedPC d 0x2059d3 else atLoop d 0x205a5f) [7] ∧
    reg (stage r (k+3)) 7 = Roles.procAddr who := by
  have res := restoreDi o h (by cases d; exact b2059c7; exact b205bea)
  obtain ⟨test,z⟩ := testAnswer o (p := atCheckedPC d 0x2059ca) (rebase res.dest (by cases d <;> rfl))
    (by cases d; exact b2059ca; exact b205bed)
  have nz : cc (stage r (k+2)) 5 = !(decide (answer = 0)) := by
    rw [cc,condHolds_5,←condHolds_4,←cc,z,res.other 0 (by decide),ax]
  have go := cond32 o (p := atCheckedPC d 0x2059cd) (rebase test.dest (by cases d <;> rfl))
    5 (if d then 0x99 else 0x8c) (!(decide (answer = 0))) nz
    (by cases d; exact b2059cd; exact b205bf0) (by cases d <;> decide)
  refine ⟨⟨(res.still.trans test.still).trans go.still,rebase go.dest ?_,?_⟩,?_⟩
  · by_cases eq : answer = 0 <;> simp only [eq,decide_true,decide_false,Bool.not_true,Bool.not_false,
      ↓reduceIte] <;> cases d <;> rfl
  · intro j nj
    rw [go.regs,test.regs,res.other j (by simpa using nj)]
  · rw [go.regs,test.regs,res.val,proc]

theorem copyWalk {cost : Nat} {answer : Word} (o : Ordinary r)
    (a : CopyBody r entry k ret sp d buf hub n)
    (h : Reached r k root (atOffset d 0x2059a3))
    (status : Contains (r.state k).cpu.external (sp+16) 0xfffffffffffffff2)
    (di : reg (stage r k) 7 = Roles.procAddr who)
    (dx : reg (stage r k) 2 = buf + num n)
    (check : Flow r k (k+10) (StackPart sp) →
      Reached r (k+10) root 0x207d00 →
      reg (stage r (k+10)) 4 = sp-8 →
      Contains (r.state (k+10)).cpu.external (sp-8) (atCheckedPC d 0x2059c7) →
      Space (r.state (k+10)).cpu.external (sp-8) 1 →
      (atCheckedPC d 0x2059c7).toNat < 2^32 →
      (reg (stage r (k+10)) 7).setWidth 32 = BitVec.ofNat 32 who.val →
      reg (stage r (k+10)) 6 = buf →
      reg (stage r (k+10)) 2 = buf + num n →
      (reg (stage r (k+10)) 1).setWidth 32 = (if d then 1 else 0) →
      let j := k+10+cost
      Pipes.Back r (k+10) j root (atCheckedPC d 0x2059c7) (sp-8) ∧
      reg (stage r j) 0 = answer ∧ Flow r (k+10) j (StackPart (sp-8))) :
    let l := k+10+cost+3
    CopyBody r entry l ret sp d buf hub n ∧
    Contains (r.state l).cpu.external (sp+16) 0xfffffffffffffff2 ∧
    Reached r l root (if answer = 0 then atCheckedPC d 0x2059d3 else atLoop d 0x205a5f) ∧
    reg (stage r l) 7 = Roles.procAddr who := by
  obtain ⟨args,saved,id,src,flag⟩ := checkArgs o h di a.bx
  have ptr := (args.kept 4 (by decide)).trans a.ptr
  have room := a.room.room.move fun _ c => c.transport args.still.frame
  have call : Pushed r (k+9) root 0x207d00 (sp-8) (atCheckedPC d 0x2059c7) := by
    cases d
    · exact Low.call o (p := 0x2059c2) args.dest (by rw [ptr]) room.fst 0x2339 b2059c2 (by decide)
    · exact Low.call o (p := 0x205be5) args.dest (by rw [ptr]) room.fst 0x2116 b205be5 (by decide)
  have bound := stackBelow room.fst
  have front : Flow r k (k+10) (StackPart sp) := (Flow.plain args.still).trans (Flow.push call (Nat.le_of_eq bound))
  obtain ⟨back,ax,middle⟩ := check front call.dest call.ptr ⟨call.keep call.entry,call.top⟩
    (room.rest.move fun _ => call.keep) (by cases d <;> decide)
    (by rw [call.regs 7 (by decide),id]) ((call.regs 6 (by decide)).trans src)
    ((call.regs 2 (by decide)).trans ((args.kept 2 (by decide)).trans dx))
    (by rw [call.regs 1 (by decide),flag])
  obtain ⟨exit,proc⟩ := checkResult o back.dest ax
    ((back.keep 12 (by decide) (by decide)).trans ((call.regs 12 (by decide)).trans saved))
  have flow := (front.trans (middle.allow fun x hx => ⟨hx.1,by have := hx.2; omega⟩)).trans
    (Flow.plain exit.still)
  obtain ⟨_,mid,last,_⟩ := a.room.addr
  refine ⟨a.step (flow.allow fun x hx => ⟨hx.1,by have := hx.2; omega⟩) ?_,
    status.above (sp := sp) (by omega) ?_,exit.dest,proc⟩
  · intro j hj
    rw [exit.kept j (by rcases hj with rfl|rfl|rfl|rfl|rfl <;> decide)]
    by_cases four : j = 4
    · rw [four,back.ptr,BitVec.sub_add_cancel,a.ptr]
    rw [back.keep j (by rcases hj with rfl|rfl|rfl|rfl|rfl <;> decide) four,call.regs j four,
      args.kept j (by rcases hj with rfl|rfl|rfl|rfl|rfl <;> decide)]
  · exact fun x lo hi => flow.frame x (.inl hi) fun hit => Nat.not_lt_of_ge lo hit.2

end Transfer
end JobChannel.HTTPS.Agent.Low
