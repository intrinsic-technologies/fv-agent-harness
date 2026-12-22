import Harness.Proofs.ToolsSharedRun

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.ToolsShared
open X86.Machine Kernel.Spec.Platform Kernel.Spec.Layout Harness.Spec.Runtime
open Low (Word num)
open Low.Channel (fdOfile ofileIdx ofileKind)
open Low.Ramfs (filePosition requestedRead ramfsByte writePosition noSpace Exhausted)
open Low.Irq.Low.Sched (M R)

variable {r : KernelRun} {v : Low.Irq.View} {j h k t z : Nat} {p : Fin 16}
  {P : Nat → Prop}

def requested (r : KernelRun) (j : Nat) := Low.amount (r.state j).cpu.GPR[2]

structure OpenFile (v : Low.Irq.View) (j h : Nat) (p : Fin 16)
    (fd : Fin 32) (o : Fin 128) (i : Fin 256) : Prop where
  desc : (v.real.state j).cpu.GPR[7] = num fd.val
  table : fdOfile (M v h) p fd = o.val + 1
  file : ofileKind (M v h) o = 1
  inode : ofileIdx (M v h) o = BitVec.ofNat 32 i.val

def UserSpan (v : Low.Irq.View) (j h : Nat) (p : Fin 16) (len : Nat) (write : Bool) (pa : Word) :=
  let buf := (v.real.state j).cpu.GPR[6]
  (∃ live, Startup.Window.Span live buf.toNat len ∧ pa = Low.Transfer.userAt (Low.Transfer.homeOf p) buf) ∨
    Low.Transfer.HybridCopy.Span (M v h) p buf len write pa

theorem UserSpan.physical {len : Nat} {write : Bool} {pa : Word}
    (span : UserSpan v j h p len write pa) (sim : Low.Irq.FiniteSimulation v t) (i : Nat) (lt : i < len) :
    (v.real.state (v.cut t)).cpu.external[pa + num i]? = (M v t)[pa + num i]? := by
  have hi : 2^32 ≤ (pa + num i).toNat := by
    rcases span with ⟨live,sp,rfl⟩ | hybrid
    · exact (Low.Transfer.userByte_bounds p sp lt).1
    · exact (hybrid.bounds lt).1
  exact sim.ram t (Nat.le_refl _) _ (.inr (.inr hi)) (by unfold Low.Ist2Frame; omega)

def ReadEffect (v : Low.Irq.View) (j h t : Nat) (p : Fin 16) :=
  ∃ fd o i pa, OpenFile v j h p fd o i ∧
    UserSpan v j h p (requested v.real j) true pa ∧
    let n := requestedRead (M v h) o i (requested v.real j)
    R v t 0 = num n ∧
    filePosition (M v t) o = filePosition (M v h) o + num n ∧
    ∀ b < n, (v.real.state (v.cut t)).cpu.external[pa + num b]? =
      some (ramfsByte (M v h) i ((filePosition (M v h) o).toNat + b))

def WriteEffect (v : Low.Irq.View) (j h t : Nat) (p : Fin 16) :=
  ∃ fd o i done pa, OpenFile v j h p fd o i ∧
    UserSpan v j h p (requested v.real j) false pa ∧
    let result := if done = 0 then noSpace else num done
    R v t 0 = result ∧ done ≤ requested v.real j ∧
    (done < requested v.real j → Exhausted (M v t)) ∧
    filePosition (M v t) o =
      if result.toInt ≤ 0 then writePosition (M v h) o i else writePosition (M v h) o i + result

theorem DispatchAbi.descriptor {root ret buf asked : Word} {slot : Fin 16}
    {fd : Fin 32} {o : Fin 128} {wr : Bool} {depth n : Nat}
    (a : DispatchAbi false v j h p n P)
    (f : Low.Irq.Low.Ramfs.FileEntry v h root ret wr depth slot fd o buf asked)
    (nr : n ∈ [0,1,23,24]) :
    p = slot ∧ (v.real.state j).cpu.GPR[7] = num fd.val ∧
      buf = (v.real.state j).cpu.GPR[6] ∧ asked = (v.real.state j).cpu.GPR[2] := by
  letI : Bindings := Low.Irq.Low.binding v h
  have entry := f.toEntering.dest
  have sep : Low.sysPC wr ≠ 0x200c70 := by cases wr <;> decide
  have ip : (v.state h).cpu.RIP = Low.sysPC wr := entry.pc
  obtain ⟨arg,addr,count⟩ := a.args nr (ip ▸ sep)
  exact ⟨a.served entry sep f.proc,arg.symm.trans f.arg,f.address.symm.trans addr,f.count.symm.trans count⟩

theorem Body.readEffect (b : Body v j k h t p 0 P) (a : DispatchAbi false v j h p 0 P) :
    ReadEffect v j h t p := by
  have out := b.post
  have route := a.route
  rw [IoBranch] at route
  rcases route with small | hybrid
  · obtain ⟨root,ret,buf,asked,slot,fd,o,i,_,_,file,_,ix,copy,_,_,_,_,rfl⟩ := small
    obtain ⟨rfl,desc,ptr,eq⟩ := a.descriptor file (by decide)
    rw [eq] at out
    rw [ptr,eq] at copy
    have span : UserSpan v j h p (requested v.real j) true
        (Low.Transfer.userAt (Low.Transfer.homeOf p) (v.real.state j).cpu.GPR[6]) :=
      .inl ⟨_,copy.span,rfl⟩
    refine ⟨fd,o,i,_,⟨desc,file.handle,file.file,ix⟩,span,out.rax,out.cursor,?_⟩
    intro i lt
    rw [span.physical (b.start.sim.prefixAt b.covered) i (Nat.lt_of_lt_of_le lt (Nat.min_le_left _ _)),←ptr]
    exact out.bytes i lt
  · obtain ⟨root,ret,buf,asked,slot,fd,o,i,_,pa,file,_,ix,copy,_,_,_,_,rfl⟩ := hybrid
    obtain ⟨rfl,desc,ptr,eq⟩ := a.descriptor file (by decide)
    rw [eq] at out
    rw [ptr,eq] at copy
    have span : UserSpan v j h p (requested v.real j) true pa := .inr copy.span
    refine ⟨fd,o,i,pa,⟨desc,file.handle,file.file,ix⟩,span,out.rax,out.cursor,?_⟩
    intro i lt
    rw [span.physical (b.start.sim.prefixAt b.covered) i (Nat.lt_of_lt_of_le lt (Nat.min_le_left _ _))]
    exact out.bytes i lt

theorem Body.writeEffect (b : Body v j k h t p 1 P) (a : DispatchAbi false v j h p 1 P) :
    WriteEffect v j h t p := by
  have out := b.post
  have route := a.route
  rw [IoBranch] at route
  rcases route with small | hybrid
  · obtain ⟨root,ret,buf,asked,slot,fd,o,i,_,_,file,_,ix,copy,_,_,_,_,rfl⟩ := small
    obtain ⟨rfl,desc,ptr,eq⟩ := a.descriptor file (by decide)
    rw [eq] at out
    rw [ptr,eq] at copy
    obtain ⟨done,write,le,short⟩ := out
    exact ⟨fd,o,i,done,_,⟨desc,file.handle,file.file,ix⟩,.inl ⟨_,copy.span,rfl⟩,
      write.rax,le,short,write.cursor⟩
  · obtain ⟨root,ret,buf,asked,slot,fd,o,i,_,_,file,_,ix,copy,_,_,_,_,rfl⟩ := hybrid
    obtain ⟨rfl,desc,ptr,eq⟩ := a.descriptor file (by decide)
    rw [eq] at out
    rw [ptr,eq] at copy
    obtain ⟨done,write,le,short⟩ := out
    exact ⟨fd,o,i,done,_,⟨desc,file.handle,file.file,ix⟩,.inr copy.span,
      write.rax,le,short,write.cursor⟩

def endpoint (wr : Bool) : Harness.Pipe := if wr then .result else .command

theorem DispatchAbi.actor {root ret buf asked : Word} {d : Harness.Pipe} {wr : Bool} {n : Nat}
    (a : DispatchAbi true v j h 1 n P)
    (f : Low.Irq.Low.Syscall v h root ret d wr buf asked) (nr : n ∈ [0,1,23,24]) :
    d = endpoint wr ∧ buf = (v.real.state j).cpu.GPR[6] ∧ asked = (v.real.state j).cpu.GPR[2] := by
  letI : Bindings := Low.Irq.Low.binding v h
  have entry := f.toEntering.dest
  have sep : Low.sysPC wr ≠ 0x200c70 := by cases wr <;> decide
  have ip : (v.state h).cpu.RIP = Low.sysPC wr := entry.pc
  obtain ⟨_,addr,count⟩ := a.args nr (ip ▸ sep)
  have slot : 1 = Pipes.actor d wr := a.served entry sep f.proc
  refine ⟨?_,f.address.symm.trans addr,f.count.symm.trans count⟩
  cases d <;> cases wr <;> first | rfl | contradiction

def PipeEffect (v : Low.Irq.View) (j h : Nat) (wr : Bool) :=
  ∃ root ret len, Low.Irq.Low.Syscall v h root ret (endpoint wr) wr
    (v.real.state j).cpu.GPR[6] (v.real.state j).cpu.GPR[2] ∧
    Low.Irq.Low.decision v h (endpoint wr) wr (v.real.state j).cpu.GPR[2] = .copy len ∧
    (wr = true → ∃ pa data, Pipes.HoldsBytes (M v h) pa data ∧ data.length = len ∧
      UserSpan v j h 1 len false pa)

theorem DispatchAbi.command (a : DispatchAbi true v j h 1 0 P) : PipeEffect v j h false := by
  have route := a.route
  rw [IoBranch] at route
  rcases route with small | hybrid
  · obtain ⟨root,ret,buf,asked,d,_,len,call,_,pick,_⟩ := small
    obtain ⟨rfl,rfl,rfl⟩ := a.actor call (by decide)
    exact ⟨root,ret,len,call,pick,by intro h; contradiction⟩
  · obtain ⟨root,ret,buf,asked,d,_,len,call,_,pick,_⟩ := hybrid
    obtain ⟨rfl,rfl,rfl⟩ := a.actor call (by decide)
    exact ⟨root,ret,len,call,pick,by intro h; contradiction⟩

theorem DispatchAbi.result (a : DispatchAbi true v j h 1 1 P) : PipeEffect v j h true := by
  have route := a.route
  rw [IoBranch] at route
  rcases route with small | hybrid
  · obtain ⟨root,ret,buf,asked,d,_,data,call,_,pick,copy,bytes,_⟩ := small
    obtain ⟨rfl,rfl,rfl⟩ := a.actor call (by decide)
    exact ⟨root,ret,data.length,call,pick,fun _ => ⟨_,_,bytes,rfl,.inl ⟨_,copy.span,rfl⟩⟩⟩
  · obtain ⟨root,ret,buf,asked,d,_,data,call,_,pick,copy,bytes,_⟩ := hybrid
    obtain ⟨rfl,rfl,rfl⟩ := a.actor call (by decide)
    exact ⟨root,ret,data.length,call,pick,fun _ => ⟨_,_,bytes,rfl,.inr copy.span⟩⟩

structure IOEffect (wire : Bool) (v : Low.Irq.View) (j h t : Nat) (p : Fin 16) (n : Nat) : Prop where
  read : wire = false → n = 0 → ReadEffect v j h t p
  write : wire = false → n = 1 → WriteEffect v j h t p
  command : wire = true → p = 1 → n = 0 → PipeEffect v j h false
  result : wire = true → p = 1 → n = 1 → PipeEffect v j h true

theorem Body.io {wire : Bool} {n : Nat} (b : Body v j k h t p n P)
    (a : DispatchAbi wire v j h p n P) : IOEffect wire v j h t p n := by
  constructor
  · rintro rfl rfl; exact b.readEffect a
  · rintro rfl rfl; exact b.writeEffect a
  · rintro rfl rfl rfl; exact a.command
  · rintro rfl rfl rfl; exact a.result

def HandlerIO (wire : Bool) (r : KernelRun) (j z : Nat) (p : Fin 16) (n : Nat) :=
  ∃ (v : Low.Irq.View) (k h t x last : Nat) (P : Nat → Prop),
    v.real = r ∧ v.cut last = z ∧ Body v j k h t p n P ∧ h ≤ t ∧ t ≤ x ∧
    Low.Irq.Low.ExcEntry.Returned v x last p ∧
    DispatchAbi wire v j h p n P ∧ Lifecycle v h t p n ∧ IOEffect wire v j h t p n

theorem Procedure.io {wire : Bool} {n : Nat} (call : Procedure wire r j z p n) :
    HandlerIO wire r j z p n := by
  obtain ⟨v,k,h,t,x,last,P,real,cut,b,le,next,ret,abi,_,_,life⟩ := call
  exact ⟨v,k,h,t,x,last,P,real,cut,b,le,next,ret,abi,life,b.io abi⟩

structure IOTrace (r : KernelRun) (k l : Nat) (ops : List KernelOp) : Prop where
  workspace : ∀ pre a post act, ops = pre ++ a :: post → a.request.attempt = some act →
    HandlerIO false r a.entry a.finish a.caller (KernelRamfs.nr act.op)
  control : ∀ j, k ≤ j → j < l → ControlEntry r j →
    ∀ t, j < t → t ≤ l → Resumed r t →
      ∃ z val, z ≤ t ∧ KernelReturn r j z 1 (r.state j).cpu.GPR[0].toNat val ∧
        HandlerIO true r j z 1 (r.state j).cpu.GPR[0].toNat

theorem Syscalls.io {l : Nat} {ops : List KernelOp} (calls : Syscalls r k l ops) : IOTrace r k l ops := by
  refine ⟨fun pre a post act part eq => (calls.projected pre a post act part eq).io,?_⟩
  intro i lo hi hit t first last back
  obtain ⟨z,val,order,call,inner⟩ := (calls.internal i lo hi hit).2 t first last back
  exact ⟨z,val,order,call,inner.io⟩

theorem SharedRun.io {l : Nat} {ops : List KernelOp} {init : Harness.Workspace.Initial}
    {reqs : List Harness.Workspace.Request} (run : SharedRun r k l init reqs ops) :
    IOTrace r k l ops := run.syscalls.io

end JobChannel.HTTPS.Agent.ToolsShared
