import Harness.Proofs.ElfFrame
import Harness.Proofs.ElfZero

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.Low.ElfExec
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Sched (R D M field area Trail Slot)
open _root_.JobChannel.HTTPS.Agent.Low.Channel
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add)

variable {root ret sp p q a x w : Word} {r : KernelRun} {k l u n : Nat} {s : Slot}

open _root_.JobChannel.HTTPS.Agent.Low.Direct (virtualAt stackBelow)
open Transfer (userByte homeOf userAt)
open Startup.Window (Span Present)
variable {m m' : Ram} {src dst buf hub off info : Word} {i j t depth : Nat}
variable {A B : Nat → Prop} {P : Word → Prop}

structure Body (ph : Phase) where
  r : KernelRun
  root : Word
  first : Nat
  c : Scope

variable {ph : Phase} {f : Body ph} {z : Prop} {d : BitVec 5}

structure Point (f : Body ph) (k : Nat) (pc : Word) : Prop where
  dest : Reached f.r k f.root pc
  trail : Trail f.r f.first k (ph.mask f.c)
  ptr : R f.r k 4 = R f.r f.first 4
  err : ph = .validate → R f.r k 3 = noexec
  base : ph = .load → R f.r k 5 = f.c.sp + 40

def Guard (f : Body ph) (op : Op ph) :=
  ∀ {k : Nat}, Point f k op.pc → op.guard f.c f.r k

def From (f : Body ph) (p : Word) (z : Prop) := ∀ {k}, Point f k p → z

def Counted (f : Body ph) (p : Word) (d : BitVec 5) (w : Word) (z : Prop) :=
  ∀ {k}, Point f k p → R f.r k d = w → z

theorem Point.step (h : Point f k p) (o : Ordinary f.r) (op : Op ph) (pc : op.pc = p)
    (gd : op.guard f.c f.r k) (stk : 4 ∉ op.kill)
    (bx : ph = .validate → 3 ∉ op.kill) (bp : 5 ∉ op.kill := by decide) :
    Point f (k+1) (op.next f.r k) ∧ Unchanged f.r k (k+1) op.kill := by
  obtain ⟨e,tr,same⟩ := op.sound o (Transfer.rebase h.dest pc.symm) gd
  exact ⟨⟨e,h.trail.trans tr,(same 4 stk).trans h.ptr,
    fun eq => (same 3 (bx eq)).trans (h.err eq),fun eq => (same 5 bp).trans (h.base eq)⟩,same⟩

theorem pointCases {b : Bool} (h : Point f k (if b then p else q)) :
    Point f k p ∨ Point f k q := by
  cases b
  · exact .inr h
  · exact .inl h

theorem countLoop (body : ∀ {j}, Point f j p →
    (∀ {l}, Point f l p → (R f.r j d).toNat < (R f.r l d).toNat → z) → z) :
    From f p z := by
  have go (n : Nat) : ∀ {j}, Point f j p → 2^64 - (R f.r j d).toNat ≤ n → z := by
    induction n with
    | zero =>
      intro j _ bound
      have := (R f.r j d).isLt
      omega
    | succ n ih =>
      intro j h bound
      exact body h fun next lt => ih next (by omega)
  exact fun {_} h => go (2^64) h (by omega)

theorem counterAdvance {a b c : Word} (eq : c = a+b)
    (pos : 0 < b.toNat) (hi : a.toNat + b.toNat < 2^64) : a.toNat < c.toNat := by
  rw [eq,BitVec.toNat_add,Nat.mod_eq_of_lt hi]
  omega

structure Invocation (f : Body ph) (k : Nat) (pc ret : Word) : Prop where
  dest : Reached f.r k f.root pc
  top : Contains (M f.r k) (R f.r k 4) ret
  low : ret.toNat < 2^32
  le : (R f.r k 4).toNat ≤ f.c.sp.toNat
  path : Trail f.r f.first k (ph.mask f.c)

def Calls (f : Body ph) (pc ret : Word) (args : Nat → Prop) :=
  ∀ {k}, Invocation f k pc ret → args k

def BackTo (f : Body ph) (k : Nat) (ret : Word) :=
  ∃ l, AbiReturn f.r k l f.root ret (R f.r k 4) (ph.mask f.c)

theorem Point.invocation (h : Point f k p) (e : Pushed f.r k f.root q (R f.r k 4-8) ret)
    (le : (R f.r k 4).toNat ≤ f.c.sp.toNat) (low : ret.toNat < 2^32) :
    Invocation f (k+1) q ret := by
  obtain ⟨fl,lim⟩ := Transfer.pushAt e le
  have tr := h.trail.trans (trailOfFlow fl fun _ hit => ph.stack f.c hit)
  refine ⟨e.dest,?_,low,lim,tr⟩
  unfold Sched.R
  rw [e.ptr]
  exact ⟨e.keep e.entry,e.top⟩

theorem Point.invoke (h : Point f k p) (e : Pushed f.r k f.root q (R f.r k 4-8) ret)
    (le : (R f.r k 4).toNat ≤ f.c.sp.toNat) (low : ret.toNat < 2^32)
    (run : Invocation f (k+1) q ret → BackTo f (k+1) ret) :
    ∃ l, Point f l ret ∧ ∀ d, callee d → d ≠ 4 → R f.r l d = R f.r k d := by
  have inv := h.invocation e le low
  have tr := inv.path
  obtain ⟨l,back⟩ := run inv
  have keep (d) (hc : callee d) (ne : d ≠ 4) := (back.keep d hc ne).trans (e.regs d ne)
  refine ⟨l,⟨back.dest,tr.trans back.trail,?_,fun eq => (keep 3 (by decide) (by decide)).trans
    (h.err eq),fun eq => (keep 5 (by decide) (by decide)).trans (h.base eq)⟩,keep⟩
  refine back.ptr.trans ?_
  unfold Sched.R
  rw [e.ptr,BitVec.sub_add_cancel]
  exact h.ptr

theorem Invocation.atCall {a b c d : Word} (h : Invocation f k p ret)
    (di : R f.r k 7 = a) (si : R f.r k 6 = b) (dx : R f.r k 2 = c) (cx : R f.r k 1 = d) :
    AtCall f.r k f.root p ret (R f.r k 4) a b c d :=
  ⟨h.dest,rfl,h.top.toCell,h.top.value,di,si,dx,cx⟩

def Target (f : Body ph) (dst : Nat → Word) (n : Nat) :=
  ∀ i < n, ph.mask f.c (dst i).toNat

theorem Invocation.readBack {out : Nat → Word} (h : Invocation f k p ret)
    (v : SyscallResult f.r k l f.root ret (R f.r k 4) w (ramReadMask (R f.r k 4) out n))
    (target : Target f out n) : BackTo f k ret := by
  refine ⟨l,v.dest,v.rsp,v.callee,trailOfFlow v.flow ?_⟩
  rintro x (st|⟨i,lt,rfl⟩)
  · exact ph.stack f.c ⟨st.1,Nat.lt_of_lt_of_le st.2 h.le⟩
  · exact target i lt

abbrev FileData := Word → Nat → Option UInt8
variable {file : FileData}

def CopyDest (f : Body ph) (out : Nat → Word) (n : Nat) :=
  match ph with
  | .validate => out = localByte 0x629580 ∧ n = 64
  | .load => ∃ (buf : Word) (live : Present), out = userByte f.c.who buf ∧ Span live buf.toNat n
  | .commit => False

theorem copyTarget {out : Nat → Word} (dest : CopyDest f out n) : Target f out n := by
  cases ph
  · obtain ⟨rfl,rfl⟩ := dest
    intro i lt
    apply Or.inr
    left
    unfold localByte num
    rw [small_add (by change 0x629580 + i < _; omega)]
    change 0x629580 ≤ 0x629580 + i ∧ 0x629580 + i < 0x629940
    omega
  · obtain ⟨buf,live,rfl,span⟩ := dest
    exact fun i lt => .inr (.inr (byteInSlot _ span lt))
  · exact False.elim dest

def FileArgs (f : Body ph) (depth k : Nat) :=
  Space (M f.r k) (R f.r k 4) depth ∧
  ∃ (out : Nat → Word) (n : Nat), R f.r k 2 = virtualAt (out 0) ∧ R f.r k 1 = num n ∧
    0 < n ∧ n ≤ 4096 ∧ Range (M f.r k) out n ∧
    (∀ j < n, ∀ i < n, out j = out i → j = i) ∧ CopyDest f out n

theorem fileRun (cb : RamfsReadCb f.r f.root depth file)
    (h : Invocation f k 0x203380 ret) (args : FileArgs f depth k) : BackTo f k ret := by
  obtain ⟨room,out,n,dx,cx,pos,cap,range,inj,target⟩ := args
  obtain ⟨_,_,ans,_⟩ := cb.run (h.atCall rfl rfl dx cx) h.low room pos cap range inj
  exact h.readBack ans (copyTarget target)

def MemArgs (f : Body ph) (k : Nat) :=
  Direct.Mapped f.r k f.root ∧ Cell (M f.r k) (R f.r k 4-8) ∧
  ∃ (src out : Nat → Word) (n : Nat), Batch (M f.r k) src out n ∧
    R f.r k 7 = virtualAt (out 0) ∧ R f.r k 6 = virtualAt (src 0) ∧
    R f.r k 2 = num n ∧ 0 < n ∧ n ≤ 4096 ∧ CopyDest f out n

theorem memRun (o : Ordinary f.r) (h : Invocation f k 0x206e60 ret)
    (args : MemArgs f k) : BackTo f k ret := by
  obtain ⟨map,room,src,out,n,batch,di,si,dx,pos,cap,target⟩ := args
  obtain ⟨dest,ptr,keep,mv⟩ := memcpyAny o h.dest map room rfl h.top h.low batch di si dx pos cap
  refine h.readBack (w := R f.r (k+7+5*n+2) 0) ⟨dest,ptr,rfl,?_,mv.flow⟩ (copyTarget target)
  have all : ∀ j, callee j → j ≠ 4 → j ∉ Direct.copyClobbers := by decide +kernel
  exact fun j a b => keep j (all j a b)

def ReadArgs (f : Body .validate) (depth : Nat) (file : FileData) (k : Nat) :=
  Direct.Mapped f.r k f.root ∧ Space (M f.r k) (R f.r k 4) (depth+5) ∧
  (R f.r k 4).toNat ≤ (R f.r k 7).toNat ∧
  let out := localByte 0x6295c0
  ∃ n bytes kind inode pa size,
    R f.r k 2 = virtualAt (out 0) ∧ R f.r k 1 = num n ∧
    ReadData (M f.r k) (R f.r k 7) (R f.r k 6) out n file bytes kind inode pa size ∧
    n ≤ 16*56

theorem readRun {f : Body .validate} (o : Ordinary f.r) (cb : RamfsReadCb f.r f.root depth file)
    (h : Invocation f k 0x2061b0 ret) (args : ReadArgs f depth file k) : BackTo f k ret := by
  obtain ⟨map,room,le,n,bytes,kind,inode,pa,size,dx,cx,dataS,cap⟩ := args
  obtain ⟨_,_,ans,_⟩ := elf_read o cb (h.atCall rfl rfl dx cx) h.low map room le dataS (by omega)
  apply h.readBack ans
  intro i lt
  apply Or.inr
  left
  unfold localByte num
  rw [small_add (by change 0x6295c0 + i < _; omega)]
  change 0x629580 ≤ 0x6295c0+i ∧ 0x6295c0+i < 0x629940
  omega

end JobChannel.HTTPS.Agent.Low.ElfExec
