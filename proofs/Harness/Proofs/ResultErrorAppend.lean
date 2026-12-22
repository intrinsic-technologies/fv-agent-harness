import Harness.Proofs.ResultErrorEntry

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2800000

namespace JobChannel.HTTPS.Agent.ProcessResults.Err
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsArgs (CStringAt)
open _root_.JobChannel.Harness (literal)
open Harness.Spec.Headline
open Overflow

variable {track : Prop} {origin s t u a b : CPU} {xs path : Bytes} {name : String} {ret : Nat}

private theorem args67 {x y : Word}
    (eq : gpr u = setReg (setReg (gpr t) 6 x) 7 y) : Keep t u [6,7] := by
  intro j ne
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
  simp only [eq,setReg,ite_eq_right ne.1,ite_eq_right ne.2]

private theorem args76 {x y : Word}
    (eq : gpr u = setReg (setReg (gpr t) 7 x) 6 y) : Keep t u [6,7] := by
  intro j ne
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
  simp only [eq,setReg,ite_eq_right ne.1,ite_eq_right ne.2]

theorem quoted (lib : Library track) (h : Body track origin s t ret 0x2287 xs)
    (dst : gpr t 7 = 0x10000c000) (src : gpr t 6 = gpr s 7)
    (msg : Message (gpr s 7) (literal name))
    (data : CStringAt s 0x10002c0d0 path) (bound : path.length ≤ 299) :
    ∃ u, Body track origin s u ret 0x22b9
      (xs ++ literal name ++ literal "(\"" ++ path ++ literal "\") failed: ") := by
  obtain ⟨_,push⟩ := call2287 h.site h.writable
  obtain ⟨a,ha⟩ := h.message lib dst src msg push (by decide)
  obtain ⟨b,pb,eb⟩ := step228c ha.site.tracked
  obtain ⟨c,pc,ec⟩ := step2293 pb
  rw [eb] at ec
  have hc := ha.args pc (args67 ec)
  obtain ⟨_,openCall⟩ := call2296 hc.site hc.writable
  obtain ⟨d,hd⟩ := hc.message lib (by rw [ec]; exact ha.ptr) (by rw [ec]; rfl)
    Message.openQuote openCall (by decide)
  obtain ⟨e,pe,ee⟩ := step229b hd.site.tracked
  obtain ⟨f,pf,ef⟩ := step22a2 pe
  rw [ee] at ef
  have hf := hd.args pf (args67 ef)
  obtain ⟨_,pathCall⟩ := call22a5 hf.site hf.writable
  have address : (0x10002c0d0 : Word).toNat = 0x10002c0d0 := rfl
  obtain ⟨g,out,safe⟩ := lib.string hf.buf hf.space (by omega) (.inr (by omega))
    (hf.pathBytes data bound) (by rw [ef]; exact hd.ptr) (by rw [ef]; rfl)
    pathCall (by decide)
  have hg := hf.returned pathCall out safe
  obtain ⟨i,pi,ei⟩ := step22aa hg.site.tracked
  obtain ⟨j,pj,ej⟩ := step22b1 pi
  rw [ei] at ej
  have hj := hg.args pj (args67 ej)
  obtain ⟨_,closeCall⟩ := call22b4 hj.site hj.writable
  exact hj.message lib (by rw [ej]; exact hg.ptr) (by rw [ej]; rfl)
    Message.failed closeCall (by decide)

theorem statusDigits (lib : Library track)
    (h : Body track origin s t ret 0x22b9 xs) :
    ∃ u, Body track origin s u ret 0x22d1 (xs ++ literal (toString (gpr s 6).toInt) ++ [32]) := by
  obtain ⟨a,pa,ea⟩ := step22b9 h.site.tracked
  obtain ⟨b,pb,eb⟩ := step22bc pa
  rw [ea] at eb
  have hb := h.args pb (args76 eb)
  have arg : gpr b 6 = gpr s 6 := by rw [eb]; exact h.code
  obtain ⟨_,call⟩ := call22bf hb.site hb.writable
  obtain ⟨c,dec,digits⟩ := lib.signed hb.buf hb.space (by rw [eb]; exact h.ptr) call (by decide)
  rw [arg] at dec
  have hc := hb.returned call dec digits
  obtain ⟨d,pd,ed⟩ := step22c4 hc.site.tracked
  obtain ⟨e,pe,ee⟩ := step22c7 pd
  rw [ed] at ee
  have he := hc.args pe (args76 ee)
  obtain ⟨_,space⟩ := call22cc he.site he.writable
  obtain ⟨u,out,safe⟩ := lib.char (b := 32) he.buf he.space (by rw [ee]; exact hc.ptr)
    (by rw [octet,ee]; rfl) space (by decide)
  exact ⟨u,he.returned space out safe⟩

theorem statusName (lib : Library track) (h : Body track origin s t ret 0x22d1 xs) :
    ∃ u, Body track origin s u ret 0x22e4 (xs ++ literal (ResultIO.errno (gpr s 6).toInt)) := by
  obtain ⟨a,pa,ea⟩ := step22d1 h.site.tracked
  have ha := h.args pa (by
    intro j ne
    have ne7 : j ≠ 7 := by intro eq; subst j; exact ne (by decide)
    rw [ea,setReg,ite_eq_right ne7])
  obtain ⟨_,push⟩ := call22d4 ha.site ha.writable
  obtain ⟨b,out,safe,msg⟩ := errnoName ha.buf ha.space push (by decide)
  have arg : gpr a 7 = gpr s 6 := by rw [ea]; exact h.code
  rw [arg] at msg
  have hb := ha.returned push out (fun _ => safe)
  obtain ⟨c,pc,ec⟩ := step22d9 hb.site.tracked
  obtain ⟨d,pd,ed⟩ := step22dc pc
  rw [ec] at ed
  have hd := hb.args pd (args76 ed)
  obtain ⟨_,last⟩ := call22df hd.site hd.writable
  exact hd.message lib (by rw [ed]; exact hb.ptr) (by rw [ed]; rfl) msg last (by decide)

def report (xs : Bytes) (name : String) (path : Bytes) (v : Int) : Bytes :=
  xs ++ literal name ++ literal "(\"" ++ path ++ literal "\") failed: " ++
    literal (toString v) ++ [32] ++ literal (ResultIO.errno v)

theorem appendReport (lib : Library track)
    (call : ToolsTrace.Pushed s a 0x2270 (pcAt ret)) (room : ToolsShared.Room s)
    (low : 0x103ef0120 ≤ (stackPtr s).toNat) (buf : Accum s xs)
    (msg : Message (gpr s 7) (literal name))
    (data : CStringAt s 0x10002c0d0 path) (bound : path.length ≤ 299) :
    ∃ u, Body track a s u ret 0x22e4 (report xs name path (gpr s 6).toInt) := by
  obtain ⟨_,start,dst,src⟩ := startCall track call room low buf
  obtain ⟨_,quotedPath⟩ := quoted lib start dst src msg data bound
  obtain ⟨_,digits⟩ := statusDigits lib quotedPath
  exact statusName lib digits

end JobChannel.HTTPS.Agent.ProcessResults.Err
