import Harness.Proofs.FsForkGate

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
namespace Dispatch
open Channel
open Sched (M D R Slot)
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open Trap (mov64Imm32Step pushImm8Step)

variable {r : KernelRun} {k l u depth : Nat}
variable {root ret sp p q pc nr a b c v : Word} {slot : Slot}
variable {P : Word → Prop}

open AuthBytes

theorem route_read (o : Ordinary r) (e : Call r k root ret p 0 depth) :
    Tail r k (k+21) root ret p 0x202520 depth 8 := by
  have n8 := startTree o e (by decide)
  have n10 := cmpBranch8 (q := 0x2082b5) o n8 17 7 0x25 false b2082af b2082b3
    (by decide +kernel) (by decide) (by decide)
  have n12 := cmpBranch8 (q := 0x2082bb) o n10 8 7 0x45 false b2082b5 b2082b9
    (by decide +kernel) (by decide) (by decide)
  have n14 := cmpBranch8 (q := 0x2082c1) o n12 3 7 0x7f false b2082bb b2082bf
    (by decide +kernel) (by decide) (by decide)
  have n16 := cmpBranch32 (q := 0x2082cb) o n14 1 7 0xdd false b2082c1 b2082c5
    (by decide +kernel) (by decide) (by decide)
  obtain ⟨s, zf, _⟩ := test64SelfStep o n16.dest 0x4d 0xc0 (by decide) rfl rfl b2082cb
  have test : cc (stage r (k+18)) 4 = true := by
    rw [zf]
    change decide (R r (k+17) 8 = 0) = _
    rw [n16.number]; decide
  have t : Retained r (k+18) root 0x2084da :=
    cond32 o s.dest 4 0x206 true test b2082ce (by decide)
  have n18 := n16.advance (blockPair s t)
  exact finishTail o e n18.toFramed n18.args 0xffffa040 b2084da b2084db (by decide) (by decide)

theorem route_write (o : Ordinary r) (e : Call r k root ret p 1 depth) :
    Tail r k (k+21) root ret p 0x202720 depth 8 := by
  have n8 := startTree o e (by decide)
  have n10 := cmpBranch8 (q := 0x2082b5) o n8 17 7 0x25 false b2082af b2082b3
    (by decide +kernel) (by decide) (by decide)
  have n12 := cmpBranch8 (q := 0x2082bb) o n10 8 7 0x45 false b2082b5 b2082b9
    (by decide +kernel) (by decide) (by decide)
  have n14 := cmpBranch8 (q := 0x2082c1) o n12 3 7 0x7f false b2082bb b2082bf
    (by decide +kernel) (by decide) (by decide)
  have n16 := cmpBranch32 (q := 0x2082cb) o n14 1 7 0xdd false b2082c1 b2082c5
    (by decide +kernel) (by decide) (by decide)
  obtain ⟨s, zf, _⟩ := test64SelfStep o n16.dest 0x4d 0xc0 (by decide) rfl rfl b2082cb
  have test : cc (stage r (k+18)) 4 = false := by
    rw [zf]
    change decide (R r (k+17) 8 = 0) = _
    rw [n16.number]; decide
  have t : Retained r (k+18) root 0x2082d4 :=
    cond32 o s.dest 4 0x206 false test b2082ce (by decide)
  have n18 := n16.advance (blockPair s t)
  exact finishTail o e n18.toFramed n18.args 0xffffa446 b2082d4 b2082d5 (by decide) (by decide)

theorem route_readv (o : Ordinary r) (e : Call r k root ret p 2 depth) :
    Tail r k (k+21) root ret p 0x2028c0 depth 8 := by
  have n8 := startTree o e (by decide)
  have n10 := cmpBranch8 (q := 0x2082b5) o n8 17 7 0x25 false b2082af b2082b3
    (by decide +kernel) (by decide) (by decide)
  have n12 := cmpBranch8 (q := 0x2082bb) o n10 8 7 0x45 false b2082b5 b2082b9
    (by decide +kernel) (by decide) (by decide)
  have n14 := cmpBranch8 (q := 0x2082c1) o n12 3 7 0x7f false b2082bb b2082bf
    (by decide +kernel) (by decide) (by decide)
  have n16 := cmpBranch32 (q := 0x2083a8) o n14 1 7 0xdd true b2082c1 b2082c5
    (by decide +kernel) (by decide) (by decide)
  have n18 := cmpBranch32 (q := 0x2083b2) o n16 2 5 0xc4 false b2083a8 b2083ac
    (by decide +kernel) (by decide) (by decide)
  exact finishTail o e n18.toFramed n18.args 0xffffa508 b2083b2 b2083b3 (by decide) (by decide)

theorem route_writev (o : Ordinary r) (e : Call r k root ret p 3 depth) :
    Tail r k (k+21) root ret p 0x2029c0 depth 8 := by
  have n8 := startTree o e (by decide)
  have n10 := cmpBranch8 (q := 0x2082b5) o n8 17 7 0x25 false b2082af b2082b3
    (by decide +kernel) (by decide) (by decide)
  have n12 := cmpBranch8 (q := 0x2082bb) o n10 8 7 0x45 false b2082b5 b2082b9
    (by decide +kernel) (by decide) (by decide)
  have n14 := cmpBranch8 (q := 0x2082c1) o n12 3 7 0x7f false b2082bb b2082bf
    (by decide +kernel) (by decide) (by decide)
  have n16 := cmpBranch32 (q := 0x2083a8) o n14 1 7 0xdd true b2082c1 b2082c5
    (by decide +kernel) (by decide) (by decide)
  have n18 := cmpBranch32 (q := 0x208476) o n16 2 5 0xc4 true b2083a8 b2083ac
    (by decide +kernel) (by decide) (by decide)
  exact finishTail o e n18.toFramed n18.args 0xffffa544 b208476 b208477 (by decide) (by decide)

theorem route_close (o : Ordinary r) (e : Call r k root ret p 5 depth) :
    Tail r k (k+21) root ret p 0x202ac0 depth 8 := by
  have n8 := startTree o e (by decide)
  have n10 := cmpBranch8 (q := 0x2082b5) o n8 17 7 0x25 false b2082af b2082b3
    (by decide +kernel) (by decide) (by decide)
  have n12 := cmpBranch8 (q := 0x2082bb) o n10 8 7 0x45 false b2082b5 b2082b9
    (by decide +kernel) (by decide) (by decide)
  have n14 := cmpBranch8 (q := 0x208340) o n12 3 7 0x7f true b2082bb b2082bf
    (by decide +kernel) (by decide) (by decide)
  have n16 := cmpBranch32 (q := 0x20834a) o n14 5 7 0x9e false b208340 b208344
    (by decide +kernel) (by decide) (by decide)
  have n18 := cmpBranch32 (q := 0x20845e) o n16 4 5 0x10a true b20834a b20834e
    (by decide +kernel) (by decide) (by decide)
  exact finishTail o e n18.toFramed n18.args 0xffffa65c b20845e b20845f (by decide) (by decide)

theorem route_lseek (o : Ordinary r) (e : Call r k root ret p 6 depth) :
    Tail r k (k+23) root ret p 0x202b30 depth 8 := by
  have n8 := startTree o e (by decide)
  have n10 := cmpBranch8 (q := 0x2082b5) o n8 17 7 0x25 false b2082af b2082b3
    (by decide +kernel) (by decide) (by decide)
  have n12 := cmpBranch8 (q := 0x2082bb) o n10 8 7 0x45 false b2082b5 b2082b9
    (by decide +kernel) (by decide) (by decide)
  have n14 := cmpBranch8 (q := 0x208340) o n12 3 7 0x7f true b2082bb b2082bf
    (by decide +kernel) (by decide) (by decide)
  have n16 := cmpBranch32 (q := 0x2083e8) o n14 5 7 0x9e true b208340 b208344
    (by decide +kernel) (by decide) (by decide)
  have n18 := cmpBranch32 (q := 0x2083f2) o n16 7 4 0xee false b2083e8 b2083ec
    (by decide +kernel) (by decide) (by decide)
  have n20 := cmpBranch8 (q := 0x2083f8) o n18 6 5 0x46 false b2083f2 b2083f6
    (by decide +kernel) (by decide) (by decide)
  exact finishTail o e n20.toFramed n20.args 0xffffa732 b2083f8 b2083f9 (by decide) (by decide)

theorem route_fstat (o : Ordinary r) (e : Call r k root ret p 7 depth) :
    Tail r k (k+21) root ret p 0x202c00 depth 8 := by
  have n8 := startTree o e (by decide)
  have n10 := cmpBranch8 (q := 0x2082b5) o n8 17 7 0x25 false b2082af b2082b3
    (by decide +kernel) (by decide) (by decide)
  have n12 := cmpBranch8 (q := 0x2082bb) o n10 8 7 0x45 false b2082b5 b2082b9
    (by decide +kernel) (by decide) (by decide)
  have n14 := cmpBranch8 (q := 0x208340) o n12 3 7 0x7f true b2082bb b2082bf
    (by decide +kernel) (by decide) (by decide)
  have n16 := cmpBranch32 (q := 0x2083e8) o n14 5 7 0x9e true b208340 b208344
    (by decide +kernel) (by decide) (by decide)
  have n18 := cmpBranch32 (q := 0x2084e0) o n16 7 4 0xee true b2083e8 b2083ec
    (by decide +kernel) (by decide) (by decide)
  exact finishTail o e n18.toFramed n18.args 0xffffa71a b2084e0 b2084e1 (by decide) (by decide)

theorem route_brk (o : Ordinary r) (e : Call r k root ret p 18 depth) :
    Tail r k (k+21) root ret p 0x201090 depth 8 := by
  have n8 := startTree o e (by decide)
  have n10 := cmpBranch8 (q := 0x2082da) o n8 17 7 0x25 true b2082af b2082b3
    (by decide +kernel) (by decide) (by decide)
  have n12 := cmpBranch8 (q := 0x2082e0) o n10 26 7 0x40 false b2082da b2082de
    (by decide +kernel) (by decide) (by decide)
  have n14 := cmpBranch8 (q := 0x2082e6) o n12 21 7 0x74 false b2082e0 b2082e4
    (by decide +kernel) (by decide) (by decide)
  have n16 := cmpBranch32 (q := 0x2082f0) o n14 19 7 0xc8 false b2082e6 b2082ea
    (by decide +kernel) (by decide) (by decide)
  have n18 := cmpBranch32 (q := 0x2082fa) o n16 18 5 0x14a false b2082f0 b2082f4
    (by decide +kernel) (by decide) (by decide)
  exact finishTail o e n18.toFramed n18.args 0xffff8d90 b2082fa b2082fb (by decide) (by decide)

theorem route_mmap (o : Ordinary r) (e : Call r k root ret p 19 depth) :
    Tail r k (k+23) root ret p 0x201190 depth 8 ∧
    R r (k+23) 8 = D r k (p+0x228) 64 ∧ R r (k+23) 9 = D r k (p+0x238) 64 := by
  have n8 := startTree o e (by decide)
  have n10 := cmpBranch8 (q := 0x2082da) o n8 17 7 0x25 true b2082af b2082b3
    (by decide +kernel) (by decide) (by decide)
  have n12 := cmpBranch8 (q := 0x2082e0) o n10 26 7 0x40 false b2082da b2082de
    (by decide +kernel) (by decide) (by decide)
  have n14 := cmpBranch8 (q := 0x2082e6) o n12 21 7 0x74 false b2082e0 b2082e4
    (by decide +kernel) (by decide) (by decide)
  have n16 := cmpBranch32 (q := 0x2082f0) o n14 19 7 0xc8 false b2082e6 b2082ea
    (by decide +kernel) (by decide) (by decide)
  have n18 := cmpBranch32 (q := 0x208444) o n16 18 5 0x14a true b2082f0 b2082f4
    (by decide +kernel) (by decide) (by decide)
  have x : Changed r (k+19) root 0x20844b 8 (D r (k+19) (p+0x228) 64) :=
    load64Step o n18.dest 0x4c (by decide) 0 (.base 7 (.d32 0x228)) (by decide) rfl rfl b208444
      (by change R r (k+19) 7 + 0x228 = p + 0x228; rw [n18.args.proc])
      ((e.mem.flow n18.flow).field (off := 0x228) e.ptr (by decide))
  have f := n18.stackFlow.trans (.plain x.still)
  have arg := (x.other 7 (by decide)).trans n18.args.proc
  have y : Changed r (k+20) root 0x208452 9 (D r (k+20) (p+0x238) 64) :=
    load64Step o x.dest 0x4c (by decide) 1 (.base 7 (.d32 0x238)) (by decide) rfl rfl b20844b
      (by change reg (stage r (k+20)) 7 + 0x238 = p + 0x238; rw [arg])
      ((e.mem.flow f).field (off := 0x238) e.ptr (by decide))
  have keep (i : BitVec 5) (ne : i ≠ 8 ∧ i ≠ 9) :=
    (y.other i ne.2).trans (x.other i ne.1)
  have st := x.still.trans y.still
  have h : Framed r k (k+21) root ret 0x208452 depth 8 :=
    ⟨y.dest, n18.stack.still st (keep 4 (by decide)), (keep 4 (by decide)).trans n18.rsp,
      fun i hi h4 h5 => (keep i ((by decide +kernel : ∀ j, callee j → j ≠ 8 ∧ j ≠ 9) i hi)).trans
        (n18.saved i hi h4 h5), n18.flow.trans (.plain st)⟩
  have args : Inputs r k (k+21) p :=
    ⟨(keep 7 (by decide)).trans n18.args.proc, (keep 6 (by decide)).trans n18.args.first,
     (keep 2 (by decide)).trans n18.args.second, (keep 1 (by decide)).trans n18.args.third⟩
  obtain ⟨t, same⟩ := finishTailRegs (q := 0x201190) o e h args 0xffff8d38 b208452 b208453
    (by decide) (by decide)
  exact ⟨t, (same 8 (by decide) (by decide)).trans ((y.other 8 (by decide)).trans
    (x.val.trans (fieldRead (off := 0x228) n18.stackFlow e.ptr (by decide)))),
    (same 9 (by decide) (by decide)).trans (y.val.trans
      (fieldRead (off := 0x238) f e.ptr (by decide)))⟩

theorem route_munmap (o : Ordinary r) (e : Call r k root ret p 20 depth) :
    Tail r k (k+21) root ret p 0x201340 depth 8 := by
  have n8 := startTree o e (by decide)
  have n10 := cmpBranch8 (q := 0x2082da) o n8 17 7 0x25 true b2082af b2082b3
    (by decide +kernel) (by decide) (by decide)
  have n12 := cmpBranch8 (q := 0x2082e0) o n10 26 7 0x40 false b2082da b2082de
    (by decide +kernel) (by decide) (by decide)
  have n14 := cmpBranch8 (q := 0x2082e6) o n12 21 7 0x74 false b2082e0 b2082e4
    (by decide +kernel) (by decide) (by decide)
  have n16 := cmpBranch32 (q := 0x2083b8) o n14 19 7 0xc8 true b2082e6 b2082ea
    (by decide +kernel) (by decide) (by decide)
  have n18 := cmpBranch32 (q := 0x2083c2) o n16 20 5 0xba false b2083b8 b2083bc
    (by decide +kernel) (by decide) (by decide)
  exact finishTail o e n18.toFramed n18.args 0xffff8f78 b2083c2 b2083c3 (by decide) (by decide)

theorem route_arch_prctl (o : Ordinary r) (e : Call r k root ret p 21 depth) :
    Tail r k (k+21) root ret p 0x2013a0 depth 8 := by
  have n8 := startTree o e (by decide)
  have n10 := cmpBranch8 (q := 0x2082da) o n8 17 7 0x25 true b2082af b2082b3
    (by decide +kernel) (by decide) (by decide)
  have n12 := cmpBranch8 (q := 0x2082e0) o n10 26 7 0x40 false b2082da b2082de
    (by decide +kernel) (by decide) (by decide)
  have n14 := cmpBranch8 (q := 0x2082e6) o n12 21 7 0x74 false b2082e0 b2082e4
    (by decide +kernel) (by decide) (by decide)
  have n16 := cmpBranch32 (q := 0x2083b8) o n14 19 7 0xc8 true b2082e6 b2082ea
    (by decide +kernel) (by decide) (by decide)
  have n18 := cmpBranch32 (q := 0x20847c) o n16 20 5 0xba true b2083b8 b2083bc
    (by decide +kernel) (by decide) (by decide)
  exact finishTail o e n18.toFramed n18.args 0xffff8f1e b20847c b20847d (by decide) (by decide)

theorem route_wait4 (o : Ordinary r) (e : Call r k root ret p 24 depth) :
    Tail r k (k+23) root ret p 0x201c50 depth 8 := by
  have n8 := startTree o e (by decide)
  have n10 := cmpBranch8 (q := 0x2082da) o n8 17 7 0x25 true b2082af b2082b3
    (by decide +kernel) (by decide) (by decide)
  have n12 := cmpBranch8 (q := 0x2082e0) o n10 26 7 0x40 false b2082da b2082de
    (by decide +kernel) (by decide) (by decide)
  have n14 := cmpBranch8 (q := 0x20835a) o n12 21 7 0x74 true b2082e0 b2082e4
    (by decide +kernel) (by decide) (by decide)
  have n16 := cmpBranch32 (q := 0x2083fe) o n14 23 7 0x9a true b20835a b20835e
    (by decide +kernel) (by decide) (by decide)
  have n18 := cmpBranch32 (q := 0x208408) o n16 25 4 0xde false b2083fe b208402
    (by decide +kernel) (by decide) (by decide)
  have n20 := cmpBranch32 (q := 0x208412) o n18 24 5 0xe0 false b208408 b20840c
    (by decide +kernel) (by decide) (by decide)
  exact finishTail o e n20.toFramed n20.args 0xffff9838 b208412 b208413 (by decide) (by decide)

theorem route_exit_group (o : Ordinary r) (e : Call r k root ret p 25 depth) :
    Tail r k (k+21) root ret p 0x201d60 depth 8 := by
  have n8 := startTree o e (by decide)
  have n10 := cmpBranch8 (q := 0x2082da) o n8 17 7 0x25 true b2082af b2082b3
    (by decide +kernel) (by decide) (by decide)
  have n12 := cmpBranch8 (q := 0x2082e0) o n10 26 7 0x40 false b2082da b2082de
    (by decide +kernel) (by decide) (by decide)
  have n14 := cmpBranch8 (q := 0x20835a) o n12 21 7 0x74 true b2082e0 b2082e4
    (by decide +kernel) (by decide) (by decide)
  have n16 := cmpBranch32 (q := 0x2083fe) o n14 23 7 0x9a true b20835a b20835e
    (by decide +kernel) (by decide) (by decide)
  have n18 := cmpBranch32 (q := 0x2084e6) o n16 25 4 0xde true b2083fe b208402
    (by decide +kernel) (by decide) (by decide)
  exact finishTail o e n18.toFramed n18.args 0xffff9874 b2084e6 b2084e7 (by decide) (by decide)

theorem route_kill (o : Ordinary r) (e : Call r k root ret p 26 depth) :
    Tail r k (k+23) root ret p 0x201d80 depth 8 := by
  have n8 := startTree o e (by decide)
  have n10 := cmpBranch8 (q := 0x2082da) o n8 17 7 0x25 true b2082af b2082b3
    (by decide +kernel) (by decide) (by decide)
  have n12 := cmpBranch8 (q := 0x2082e0) o n10 26 7 0x40 false b2082da b2082de
    (by decide +kernel) (by decide) (by decide)
  have n14 := cmpBranch8 (q := 0x20835a) o n12 21 7 0x74 true b2082e0 b2082e4
    (by decide +kernel) (by decide) (by decide)
  have n16 := cmpBranch32 (q := 0x2083fe) o n14 23 7 0x9a true b20835a b20835e
    (by decide +kernel) (by decide) (by decide)
  have n18 := cmpBranch32 (q := 0x208408) o n16 25 4 0xde false b2083fe b208402
    (by decide +kernel) (by decide) (by decide)
  have n20 := cmpBranch32 (q := 0x2084f2) o n18 24 5 0xe0 true b208408 b20840c
    (by decide +kernel) (by decide) (by decide)
  exact finishTail o e n20.toFramed n20.args 0xffff9888 b2084f2 b2084f3 (by decide) (by decide)

theorem route_pipe2 (o : Ordinary r) (e : Call r k root ret p 27 depth) :
    Tail r k (k+21) root ret p 0x202cc0 depth 8 := by
  have n8 := startTree o e (by decide)
  have n10 := cmpBranch8 (q := 0x2082da) o n8 17 7 0x25 true b2082af b2082b3
    (by decide +kernel) (by decide) (by decide)
  have n12 := cmpBranch8 (q := 0x208320) o n10 26 7 0x40 true b2082da b2082de
    (by decide +kernel) (by decide) (by decide)
  have n14 := cmpBranch8 (q := 0x208326) o n12 30 7 0x68 false b208320 b208324
    (by decide +kernel) (by decide) (by decide)
  have n16 := cmpBranch32 (q := 0x208330) o n14 28 7 0xa8 false b208326 b20832a
    (by decide +kernel) (by decide) (by decide)
  have n18 := cmpBranch32 (q := 0x20833a) o n16 27 5 0x11e false b208330 b208334
    (by decide +kernel) (by decide) (by decide)
  exact finishTail o e n18.toFramed n18.args 0xffffa980 b20833a b20833b (by decide) (by decide)

theorem route_dup2 (o : Ordinary r) (e : Call r k root ret p 28 depth) :
    Tail r k (k+21) root ret p 0x202df0 depth 8 := by
  have n8 := startTree o e (by decide)
  have n10 := cmpBranch8 (q := 0x2082da) o n8 17 7 0x25 true b2082af b2082b3
    (by decide +kernel) (by decide) (by decide)
  have n12 := cmpBranch8 (q := 0x208320) o n10 26 7 0x40 true b2082da b2082de
    (by decide +kernel) (by decide) (by decide)
  have n14 := cmpBranch8 (q := 0x208326) o n12 30 7 0x68 false b208320 b208324
    (by decide +kernel) (by decide) (by decide)
  have n16 := cmpBranch32 (q := 0x208330) o n14 28 7 0xa8 false b208326 b20832a
    (by decide +kernel) (by decide) (by decide)
  have n18 := cmpBranch32 (q := 0x208458) o n16 27 5 0x11e true b208330 b208334
    (by decide +kernel) (by decide) (by decide)
  exact finishTail o e n18.toFramed n18.args 0xffffa992 b208458 b208459 (by decide) (by decide)

theorem route_fcntl (o : Ordinary r) (e : Call r k root ret p 29 depth) :
    Tail r k (k+21) root ret p 0x202ec0 depth 8 := by
  have n8 := startTree o e (by decide)
  have n10 := cmpBranch8 (q := 0x2082da) o n8 17 7 0x25 true b2082af b2082b3
    (by decide +kernel) (by decide) (by decide)
  have n12 := cmpBranch8 (q := 0x208320) o n10 26 7 0x40 true b2082da b2082de
    (by decide +kernel) (by decide) (by decide)
  have n14 := cmpBranch8 (q := 0x208326) o n12 30 7 0x68 false b208320 b208324
    (by decide +kernel) (by decide) (by decide)
  have n16 := cmpBranch32 (q := 0x2083d8) o n14 28 7 0xa8 true b208326 b20832a
    (by decide +kernel) (by decide) (by decide)
  have n18 := cmpBranch32 (q := 0x2083e2) o n16 29 5 0xa6 false b2083d8 b2083dc
    (by decide +kernel) (by decide) (by decide)
  exact finishTail o e n18.toFramed n18.args 0xffffaad8 b2083e2 b2083e3 (by decide) (by decide)

theorem route_poll (o : Ordinary r) (e : Call r k root ret p 30 depth) :
    Tail r k (k+21) root ret p 0x208680 depth 8 := by
  have n8 := startTree o e (by decide)
  have n10 := cmpBranch8 (q := 0x2082da) o n8 17 7 0x25 true b2082af b2082b3
    (by decide +kernel) (by decide) (by decide)
  have n12 := cmpBranch8 (q := 0x208320) o n10 26 7 0x40 true b2082da b2082de
    (by decide +kernel) (by decide) (by decide)
  have n14 := cmpBranch8 (q := 0x208326) o n12 30 7 0x68 false b208320 b208324
    (by decide +kernel) (by decide) (by decide)
  have n16 := cmpBranch32 (q := 0x2083d8) o n14 28 7 0xa8 true b208326 b20832a
    (by decide +kernel) (by decide) (by decide)
  have n18 := cmpBranch32 (q := 0x208488) o n16 29 5 0xa6 true b2083d8 b2083dc
    (by decide +kernel) (by decide) (by decide)
  exact finishTail o e n18.toFramed n18.args 0x1f2 b208488 b208489 (by decide) (by decide)

theorem route_getpid (o : Ordinary r) (e : Call r k root ret p 31 depth) :
    Tail r k (k+21) root ret p 0x201e50 depth 8 := by
  have n8 := startTree o e (by decide)
  have n10 := cmpBranch8 (q := 0x2082da) o n8 17 7 0x25 true b2082af b2082b3
    (by decide +kernel) (by decide) (by decide)
  have n12 := cmpBranch8 (q := 0x208320) o n10 26 7 0x40 true b2082da b2082de
    (by decide +kernel) (by decide) (by decide)
  have n14 := cmpBranch8 (q := 0x20838e) o n12 30 7 0x68 true b208320 b208324
    (by decide +kernel) (by decide) (by decide)
  have n16 := cmpBranch32 (q := 0x208398) o n14 32 7 0x9a false b20838e b208392
    (by decide +kernel) (by decide) (by decide)
  have n18 := cmpBranch32 (q := 0x2083a2) o n16 31 5 0xce false b208398 b20839c
    (by decide +kernel) (by decide) (by decide)
  exact finishTail o e n18.toFramed n18.args 0xffff9aa8 b2083a2 b2083a3 (by decide) (by decide)

theorem route_clock_gettime (o : Ordinary r) (e : Call r k root ret p 32 depth) :
    Tail r k (k+21) root ret p 0x206da0 depth 8 := by
  have n8 := startTree o e (by decide)
  have n10 := cmpBranch8 (q := 0x2082da) o n8 17 7 0x25 true b2082af b2082b3
    (by decide +kernel) (by decide) (by decide)
  have n12 := cmpBranch8 (q := 0x208320) o n10 26 7 0x40 true b2082da b2082de
    (by decide +kernel) (by decide) (by decide)
  have n14 := cmpBranch8 (q := 0x20838e) o n12 30 7 0x68 true b208320 b208324
    (by decide +kernel) (by decide) (by decide)
  have n16 := cmpBranch32 (q := 0x208398) o n14 32 7 0x9a false b20838e b208392
    (by decide +kernel) (by decide) (by decide)
  have n18 := cmpBranch32 (q := 0x208470) o n16 31 5 0xce true b208398 b20839c
    (by decide +kernel) (by decide) (by decide)
  exact finishTail o e n18.toFramed n18.args 0xffffe92a b208470 b208471 (by decide) (by decide)

theorem route_getrandom (o : Ordinary r) (e : Call r k root ret p 33 depth) :
    Tail r k (k+21) root ret p 0x206bc0 depth 8 := by
  have n8 := startTree o e (by decide)
  have n10 := cmpBranch8 (q := 0x2082da) o n8 17 7 0x25 true b2082af b2082b3
    (by decide +kernel) (by decide) (by decide)
  have n12 := cmpBranch8 (q := 0x208320) o n10 26 7 0x40 true b2082da b2082de
    (by decide +kernel) (by decide) (by decide)
  have n14 := cmpBranch8 (q := 0x20838e) o n12 30 7 0x68 true b208320 b208324
    (by decide +kernel) (by decide) (by decide)
  have n16 := cmpBranch32 (q := 0x208432) o n14 32 7 0x9a true b20838e b208392
    (by decide +kernel) (by decide) (by decide)
  have n18 := cmpBranch8 (q := 0x208438) o n16 33 5 0x56 false b208432 b208436
    (by decide +kernel) (by decide) (by decide)
  exact finishTail o e n18.toFramed n18.args 0xffffe782 b208438 b208439 (by decide) (by decide)

end Dispatch
end JobChannel.HTTPS.Agent.Low
