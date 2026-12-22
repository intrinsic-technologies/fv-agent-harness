import Harness.Proofs.ProcessWorkRunChildWalk
import Harness.Proofs.ProcessWorkRunVectors

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2100000

namespace Harness.Proofs.ProcessWorkRun.Child
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.HTTPS.Agent JobChannel.Harness
open ProcessTools (Issued Active)
open Harness.Spec.Runtime ToolsShared ToolsEffects
open Kernel.Spec.Guarantees
open ProcessView (Call Next)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

attribute [local irreducible] Harness.Spec.Runtime.Run.state
variable {r : KernelRun} {q : Fin 16} {s t c x : CPU} {a : Tools.Action}
  {k n b j l h ret success : Nat} {d : Word}

structure Close (r : KernelRun) (q : Fin 16) (j : Nat) (d : Word) : Prop where
  call : Call large r.state q j
  number : (r.state j).cpu.GPR[0] = 5
  fd : (r.state j).cpu.GPR[7] = d

structure Dup (r : KernelRun) (q : Fin 16) (j : Nat) (d : Word) : Prop where
  call : Call large r.state q j
  number : (r.state j).cpu.GPR[0] = 28
  fd : (r.state j).cpu.GPR[7] = 3
  dest : (r.state j).cpu.GPR[6] = d

theorem Visit.dup (v : Visit r q b h j s) (issue : Issued r q j s)
    (number : gpr s 0 = 28) (fd : gpr s 7 = 3) (dest : gpr s 6 = d) :
    Dup r q j d :=
  ⟨issue.call,v.active.rax.trans number,(v.active.equal.regs.gpr 7).symm.trans fd,
    (v.active.equal.regs.gpr 6).symm.trans dest⟩

def Closed (r : KernelRun) (q : Fin 16) (j l : Nat) (d : Word) : Prop :=
  Close r q j d ∧ ∃ m, Next r.state q j m ∧ Quiet r q m l

def Duplicated (r : KernelRun) (q : Fin 16) (j l : Nat) (d : Word) : Prop :=
  Dup r q j d ∧ ∃ m, Next r.state q j m ∧
    (r.state m).cpu.GPR[0].msb = false ∧ Quiet r q m l

def Stdout (r : KernelRun) (q : Fin 16) (b j : Nat) : Prop :=
  ∃ m, Closed r q b m 2 ∧ Duplicated r q m j 1

def Stderr (r : KernelRun) (q : Fin 16) (b j : Nat) : Prop :=
  ∃ m, Stdout r q b m ∧ Duplicated r q m j 2

def Wired (r : KernelRun) (q : Fin 16) (b j : Nat) : Prop :=
  ∃ m, Stderr r q b m ∧ Closed r q m j 3

inductive Stage (r : KernelRun) (q : Fin 16) (b h : Nat) (a : Tools.Action) : Prop where
  | quit : (r.state h).cpu.GPR[0] = 25 → Stage r q b h a
  | reader : b = h → Close r q h 2 → Stage r q b h a
  | out : Closed r q b h 2 → Dup r q h 1 → Stage r q b h a
  | err : Stdout r q b h → Dup r q h 2 → Stage r q b h a
  | writer : Stderr r q b h → Close r q h 3 → Stage r q b h a
  | exec {j : Nat} {s : CPU} : Wired r q b j → Visit r q b h j s → Issued r q j s →
      s.RIP = pcAt 0x2141 → gpr s 0 = 23 → gpr s 7 = 0x10000317f → Vectors s a →
      ProcessResults.StackRoom s → 0x103ef0408 ≤ (stackPtr s).toNat →
      gpr s 5 = stackPtr s + 0xc0 → Stage r q b h a

private theorem failed (w : Trace r q k n b h) (v : Visit r q b h j s)
    (path : Guard s t) (ip : Binary.Site body209a t 0x20d5) (image : Loaded t.external) :
    (r.state h).cpu.GPR[0] = 25 := by
  obtain ⟨u,go,number,_⟩ := Wire.exit126 ip
  have live : Loaded u.external := by rw [go.mem]; exact image
  obtain ⟨l,_,atExit,issue⟩ := v.issue w ((route path).append go.route) live go.rip
  have eq := atExit.exit w issue number
  rw [← eq,atExit.active.rax,number]

private theorem branch (w : Trace r q k n b h) (v : Visit r q b h j s)
    (issue : Issued r q j s) (before : j < h) (under : Tools.UnderWork a.tool a.first)
    (saved : Inherited a c) (frame : Wrapper.Frame c x s ret)
    (num : gpr s 0 = 28)
    (test : ∀ z : CPU, Binary.Site body209a z ret → ∃ u : CPU,
      ToolsTrace.Cursor body209a z u (if (gpr z 0).msb then 0x20d5 else success) ∧
        gpr u = gpr z)
    (small : (pcAt ret).toNat < memoryLimit Mem := by decide) :
    (r.state h).cpu.GPR[0] = 25 ∨
      ∃ m u y, Next r.state q j m ∧ (r.state m).cpu.GPR[0].msb = false ∧
        Visit r q b h m u ∧ Guard u y ∧ Inherited a y ∧ Binary.Site body209a y success := by
  obtain ⟨m,u,next,atM,ip,mem,sp,_,rax⟩ := v.resume w issue before (.inr (.inl num))
  rw [frame.entered.rip] at ip
  obtain ⟨z,back,atZ,keep,result⟩ :=
    saved.afterDup frame under atM.active.ready ip sp mem small
  obtain ⟨y,go,same⟩ := test z atZ
  have live := keep.same go.mem (by change gpr y 4 = _; rw [same]; rfl) (by rw [same])
  cases flag : (gpr z 0).msb with
  | true =>
    rw [ite_eq_left flag] at go
    exact .inl (failed w atM (back.join (guarded go.route)) go.toSite live.image)
  | false =>
    rw [ite_eq_right (show (gpr z 0).msb ≠ true by rw [flag]; decide)] at go
    exact .inr ⟨m,u,y,next,by rw [← rax,← result,flag],atM,
      back.join (guarded go.route),live,go.toSite⟩

private theorem testErr (z : CPU) (start : Binary.Site body209a z 0x20d0) :
    ∃ u, ToolsTrace.Cursor body209a z u (if (gpr z 0).msb then 0x20d5 else 0x20e3) ∧
      gpr u = gpr z := by
  obtain ⟨u,path,keep⟩ := Wire.dupStderrSuccess start
  have eq : (if !(gpr z 0).msb then 0x20e3 else 0x20d5 : Nat) =
      (if (gpr z 0).msb then 0x20d5 else 0x20e3) := by
    cases (gpr z 0).msb <;> rfl
  rw [eq] at path
  exact ⟨u,path,keep⟩

private theorem afterWriter (w : Trace r q k n b h) (under : Tools.UnderWork a.tool a.first)
    (v : Visit r q b h j s) (issue : Issued r q j s) (prior : Stderr r q b j)
    (saved : Inherited a s) (pc : s.RIP = pcAt 0x20f0)
    (num : gpr s 0 = 5) (fd : gpr s 7 = 3) : Stage r q b h a := by
  have shut : Close r q j 3 :=
    ⟨issue.call,v.active.rax.trans num,(v.active.equal.regs.gpr 7).symm.trans fd⟩
  rcases Nat.eq_or_lt_of_le v.hi with eq | lt
  · subst j
    exact .writer prior shut
  obtain ⟨m,u,next,atM,ip,mem,sp,bp,_⟩ := v.resume w issue lt (.inl num)
  rw [pc] at ip
  have live := saved.same mem sp bp
  obtain ⟨z,path,trap,number,file,vec,room,low,base⟩ :=
    live.execArgs (live.site atM.active.ready ip) under
  obtain ⟨l,quiet,atL,ex⟩ := atM.issue w (route path) vec.image trap.rip
  exact .exec ⟨j,prior,shut,m,next,quiet⟩ atL ex trap.rip number file vec room low base

private theorem afterStderr (w : Trace r q k n b h) (under : Tools.UnderWork a.tool a.first)
    (v : Visit r q b h j s) (issue : Issued r q j s) (prior : Stdout r q b j)
    (saved : Inherited a c) (frame : Wrapper.Frame c x s 0x20d0)
    (num : gpr s 0 = 28) (fd : gpr s 7 = 3) (dst : gpr s 6 = 2) :
    Stage r q b h a := by
  have dup := v.dup issue num fd dst
  rcases Nat.eq_or_lt_of_le v.hi with eq | lt
  · subst j
    exact .err prior dup
  rcases branch (success := 0x20e3) w v issue lt under saved frame num testErr with
    quit | ⟨m,u,y,next,sign,atM,back,live,start⟩
  · exact .quit quit
  obtain ⟨z,path,trap,keep,number,arg⟩ := live.shut start
  obtain ⟨l,quiet,atL,call⟩ := atM.issue w (route (back.join path)) keep.image trap.rip
  exact afterWriter w under atL call ⟨j,prior,dup,m,next,sign,quiet⟩ keep trap.rip number arg

private theorem afterStdout (w : Trace r q k n b h) (under : Tools.UnderWork a.tool a.first)
    (v : Visit r q b h j s) (issue : Issued r q j s) (prior : Closed r q b j 2)
    (saved : Inherited a c) (frame : Wrapper.Frame c x s 0x20b8)
    (num : gpr s 0 = 28) (fd : gpr s 7 = 3) (dst : gpr s 6 = 1) :
    Stage r q b h a := by
  have dup := v.dup issue num fd dst
  rcases Nat.eq_or_lt_of_le v.hi with eq | lt
  · subst j
    exact .out prior dup
  rcases branch (success := 0x20bd) w v issue lt under saved frame num
      (fun _ => Wire.dupStdoutFailure) with quit | ⟨m,u,y,next,sign,atM,back,live,start⟩
  · exact .quit quit
  obtain ⟨z,p,t,path,keep,wrap,number,arg,target⟩ := live.stderr start
  obtain ⟨l,quiet,atL,call⟩ :=
    atM.issue w (route (back.join path)) (wrap.writes.live keep.image) wrap.entered.rip
  exact afterStderr w under atL call ⟨j,prior,dup,m,next,sign,quiet⟩ keep wrap number arg target

theorem Trace.stage (w : Trace r q k n b h) (under : Tools.UnderWork a.tool a.first)
    (live : Inherited a s) (active : Active r b q s) (le : b ≤ h)
    (ip : s.RIP = pcAt 0x20a3) (read : Close r q b 2) : Stage r q b h a := by
  rcases Nat.eq_or_lt_of_le le with eq | lt
  · subst b
    exact .reader rfl read
  have v : Visit r q b h b s := ⟨Nat.le_refl _,le,active⟩
  have issue : Issued r q b s := by
    rcases active.issue w.kernel w.cov w.pv w.low (Nat.lt_of_le_of_lt le w.high)
        live.image (by decide : 0x20a3 ∈ ProcessTools.syscallSites) ip with miss | hit
    · exact (miss.1 read.call).elim
    exact hit
  have num := active.rax.symm.trans read.number
  obtain ⟨m,u,next,atM,pc,mem,sp,bp,_⟩ := v.resume w issue lt (.inl num)
  rw [ip] at pc
  have saved := live.same mem sp bp
  obtain ⟨z,p,t,path,keep,wrap,number,arg,target⟩ :=
    saved.stdout (saved.site atM.active.ready pc)
  obtain ⟨l,quiet,atL,call⟩ :=
    atM.issue w (route path) (wrap.writes.live keep.image) wrap.entered.rip
  exact afterStdout w under atL call ⟨read,m,next,quiet⟩ keep wrap number arg target

end Harness.Proofs.ProcessWorkRun.Child
