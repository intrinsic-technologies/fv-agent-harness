import Kernel.Proofs.IngressRunShadow

namespace Kernel.Proofs.Direct.IngressFilter.Timed
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open RunIngress
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

def profile (pc : Addr) : Nat × Spend :=
  if pc.toNat < 0x207693 then
    if pc.toNat < 0x2075fe then
      if pc.toNat < 0x2075ae then
        if pc.toNat < 0x20758a then
          if pc.toNat < 0x207578 then
            if pc.toNat < 0x207570 then
              if pc.toNat < 0x207564 then
                (4, .pure)
              else if pc.toNat < 0x20756a then
                (6, .bits 0)
              else (6, .pure)
            else if pc.toNat < 0x207573 then
              (3, .bits 1)
            else if pc.toNat < 0x207575 then
              (2, .load)
            else (3, .load)
          else if pc.toNat < 0x207581 then
            if pc.toNat < 0x20757a then
              (2, .bits 1)
            else if pc.toNat < 0x20757d then
              (3, .bits 1)
            else (4, .load)
          else if pc.toNat < 0x207585 then
            (4, .load)
          else if pc.toNat < 0x207587 then
            (2, .bits 1)
          else (3, .bits 1)
        else if pc.toNat < 0x20759c then
          if pc.toNat < 0x207591 then
            if pc.toNat < 0x20758d then
              (3, .load)
            else if pc.toNat < 0x20758f then
              (2, .load)
            else (2, .bits 1)
          else if pc.toNat < 0x207594 then
            (3, .bits 1)
          else if pc.toNat < 0x207598 then
            (4, .load)
          else (4, .load)
        else if pc.toNat < 0x2075a5 then
          if pc.toNat < 0x20759e then
            (2, .bits 1)
          else if pc.toNat < 0x2075a1 then
            (3, .bits 1)
          else (4, .load)
        else if pc.toNat < 0x2075a8 then
          (3, .bits 2)
        else if pc.toNat < 0x2075ac then
          (4, .load)
        else (2, .bits 1)
      else if pc.toNat < 0x2075d9 then
        if pc.toNat < 0x2075c4 then
          if pc.toNat < 0x2075ba then
            if pc.toNat < 0x2075b3 then
              (5, .bits 1)
            else if pc.toNat < 0x2075b6 then
              (3, .bits 1)
            else (4, .load)
          else if pc.toNat < 0x2075bd then
            (3, .bits 1)
          else if pc.toNat < 0x2075c0 then
            (3, .bits 1)
          else (4, .load)
        else if pc.toNat < 0x2075cd then
          if pc.toNat < 0x2075c7 then
            (3, .bits 2)
          else if pc.toNat < 0x2075cb then
            (4, .load)
          else (2, .bits 1)
        else if pc.toNat < 0x2075d2 then
          (5, .bits 1)
        else if pc.toNat < 0x2075d5 then
          (3, .bits 1)
        else (4, .load)
      else if pc.toNat < 0x2075ec then
        if pc.toNat < 0x2075e3 then
          if pc.toNat < 0x2075dc then
            (3, .bits 1)
          else if pc.toNat < 0x2075df then
            (3, .bits 1)
          else (4, .load)
        else if pc.toNat < 0x2075e6 then
          (3, .bits 2)
        else if pc.toNat < 0x2075ea then
          (4, .load)
        else (2, .bits 1)
      else if pc.toNat < 0x2075f5 then
        if pc.toNat < 0x2075ef then
          (3, .bits 2)
        else if pc.toNat < 0x2075f3 then
          (4, .load)
        else (2, .bits 1)
      else if pc.toNat < 0x2075f8 then
        (3, .bits 2)
      else if pc.toNat < 0x2075fc then
        (4, .load)
      else (2, .bits 1)
    else if pc.toNat < 0x207647 then
      if pc.toNat < 0x207623 then
        if pc.toNat < 0x207611 then
          if pc.toNat < 0x207606 then
            if pc.toNat < 0x207601 then
              (3, .load)
            else if pc.toNat < 0x207603 then
              (2, .bits 1)
            else (3, .bits 1)
          else if pc.toNat < 0x20760a then
            (4, .load)
          else if pc.toNat < 0x20760d then
            (3, .bits 2)
          else (4, .load)
        else if pc.toNat < 0x20761a then
          if pc.toNat < 0x207613 then
            (2, .bits 1)
          else if pc.toNat < 0x207616 then
            (3, .bits 2)
          else (4, .load)
        else if pc.toNat < 0x20761c then
          (2, .bits 1)
        else if pc.toNat < 0x20761f then
          (3, .bits 2)
        else (4, .load)
      else if pc.toNat < 0x207634 then
        if pc.toNat < 0x20762a then
          if pc.toNat < 0x207625 then
            (2, .bits 1)
          else if pc.toNat < 0x207628 then
            (3, .load)
          else (2, .bits 1)
        else if pc.toNat < 0x20762d then
          (3, .bits 1)
        else if pc.toNat < 0x207631 then
          (4, .load)
        else (3, .bits 2)
      else if pc.toNat < 0x20763e then
        if pc.toNat < 0x207638 then
          (4, .load)
        else if pc.toNat < 0x20763a then
          (2, .bits 1)
        else (4, .load)
      else if pc.toNat < 0x207640 then
        (2, .bits 1)
      else if pc.toNat < 0x207643 then
        (3, .bits 1)
      else (4, .load)
    else if pc.toNat < 0x20766b then
      if pc.toNat < 0x20765a then
        if pc.toNat < 0x207650 then
          if pc.toNat < 0x20764a then
            (3, .bits 2)
          else if pc.toNat < 0x20764e then
            (4, .load)
          else (2, .bits 1)
        else if pc.toNat < 0x207653 then
          (3, .pure)
        else if pc.toNat < 0x207657 then
          (4, .pure)
        else (3, .bits 2)
      else if pc.toNat < 0x207663 then
        if pc.toNat < 0x20765d then
          (3, .bits 1)
        else if pc.toNat < 0x207661 then
          (4, .pure)
        else (2, .pure)
      else if pc.toNat < 0x207665 then
        (2, .bits 0)
      else if pc.toNat < 0x207668 then
        (3, .bits 2)
      else (3, .bits 1)
    else if pc.toNat < 0x20767f then
      if pc.toNat < 0x207675 then
        if pc.toNat < 0x20766f then
          (4, .pure)
        else if pc.toNat < 0x207672 then
          (3, .pure)
        else (3, .bits 2)
      else if pc.toNat < 0x207678 then
        (3, .bits 0)
      else if pc.toNat < 0x20767b then
        (3, .bits 1)
      else (4, .load)
    else if pc.toNat < 0x207688 then
      if pc.toNat < 0x207682 then
        (3, .bits 2)
      else if pc.toNat < 0x207685 then
        (3, .pure)
      else (3, .bits 2)
    else if pc.toNat < 0x20768e then
      if pc.toNat < 0x20768b then
        (3, .bits 1)
      else (3, .bits 2)
    else if pc.toNat < 0x207691 then
      (3, .pure)
    else (2, .bits 0)
  else if pc.toNat < 0x20773c then
    if pc.toNat < 0x2076ea then
      if pc.toNat < 0x2076bb then
        if pc.toNat < 0x2076a8 then
          if pc.toNat < 0x20769c then
            if pc.toNat < 0x207696 then
              (3, .bits 2)
            else if pc.toNat < 0x207699 then
              (3, .bits 1)
            else (3, .bits 1)
          else if pc.toNat < 0x2076a1 then
            (5, .pure)
          else if pc.toNat < 0x2076a5 then
            (4, .load)
          else (3, .bits 2)
        else if pc.toNat < 0x2076b3 then
          if pc.toNat < 0x2076ab then
            (3, .bits 0)
          else if pc.toNat < 0x2076b0 then
            (5, .load)
          else (3, .bits 0)
        else if pc.toNat < 0x2076b6 then
          (3, .bits 0)
        else if pc.toNat < 0x2076b9 then
          (3, .bits 0)
        else (2, .pure)
      else if pc.toNat < 0x2076d2 then
        if pc.toNat < 0x2076c7 then
          if pc.toNat < 0x2076be then
            (3, .pure)
          else if pc.toNat < 0x2076c3 then
            (5, .bits 1)
          else (4, .bits 2)
        else if pc.toNat < 0x2076ca then
          (3, .bits 0)
        else if pc.toNat < 0x2076cd then
          (3, .pure)
        else (5, .bits 1)
      else if pc.toNat < 0x2076dc then
        if pc.toNat < 0x2076d6 then
          (4, .bits 2)
        else if pc.toNat < 0x2076d9 then
          (3, .bits 0)
        else (3, .pure)
      else if pc.toNat < 0x2076e3 then
        (7, .bits 1)
      else if pc.toNat < 0x2076e6 then
        (3, .bits 1)
      else (4, .pure)
    else if pc.toNat < 0x207711 then
      if pc.toNat < 0x2076fe then
        if pc.toNat < 0x2076f5 then
          if pc.toNat < 0x2076ee then
            (4, .load)
          else if pc.toNat < 0x2076f1 then
            (3, .bits 2)
          else (4, .load)
        else if pc.toNat < 0x2076f7 then
          (2, .bits 1)
        else if pc.toNat < 0x2076fa then
          (3, .bits 0)
        else (4, .load)
      else if pc.toNat < 0x207707 then
        if pc.toNat < 0x207701 then
          (3, .bits 2)
        else if pc.toNat < 0x207705 then
          (4, .load)
        else (2, .bits 1)
      else if pc.toNat < 0x20770a then
        (3, .bits 0)
      else if pc.toNat < 0x20770e then
        (4, .load)
      else (3, .bits 2)
    else if pc.toNat < 0x207725 then
      if pc.toNat < 0x20771a then
        if pc.toNat < 0x207715 then
          (4, .load)
        else if pc.toNat < 0x207717 then
          (2, .bits 1)
        else (3, .bits 0)
      else if pc.toNat < 0x20771e then
        (4, .load)
      else if pc.toNat < 0x207721 then
        (3, .bits 2)
      else (4, .load)
    else if pc.toNat < 0x20772e then
      if pc.toNat < 0x207727 then
        (2, .bits 1)
      else if pc.toNat < 0x20772a then
        (3, .bits 0)
      else (4, .pure)
    else if pc.toNat < 0x207737 then
      if pc.toNat < 0x207734 then
        (6, .pure)
      else (3, .pure)
    else if pc.toNat < 0x20773a then
      (3, .bits 0)
    else (2, .pure)
  else if pc.toNat < 0x207787 then
    if pc.toNat < 0x207762 then
      if pc.toNat < 0x20774f then
        if pc.toNat < 0x207745 then
          if pc.toNat < 0x20773f then
            (3, .pure)
          else if pc.toNat < 0x207742 then
            (3, .bits 0)
          else (3, .bits 2)
        else if pc.toNat < 0x207748 then
          (3, .bits 0)
        else if pc.toNat < 0x20774d then
          (5, .load)
        else (2, .bits 1)
      else if pc.toNat < 0x207759 then
        if pc.toNat < 0x207752 then
          (3, .bits 2)
        else if pc.toNat < 0x207755 then
          (3, .bits 0)
        else (4, .pure)
      else if pc.toNat < 0x20775c then
        (3, .bits 0)
      else if pc.toNat < 0x20775f then
        (3, .bits 2)
      else (3, .bits 0)
    else if pc.toNat < 0x207776 then
      if pc.toNat < 0x20776d then
        if pc.toNat < 0x207768 then
          (6, .load)
        else if pc.toNat < 0x20776a then
          (2, .bits 1)
        else (3, .bits 0)
      else if pc.toNat < 0x207770 then
        (3, .bits 0)
      else if pc.toNat < 0x207774 then
        (4, .bits 0)
      else (2, .pure)
    else if pc.toNat < 0x20777e then
      if pc.toNat < 0x207779 then
        (3, .bits 0)
      else if pc.toNat < 0x20777b then
        (2, .pure)
      else (3, .pure)
    else if pc.toNat < 0x207781 then
      (3, .bits 0)
    else if pc.toNat < 0x207784 then
      (3, .bits 2)
    else (3, .bits 0)
  else if pc.toNat < 0x2077b2 then
    if pc.toNat < 0x20779c then
      if pc.toNat < 0x207791 then
        if pc.toNat < 0x20778c then
          (5, .load)
        else if pc.toNat < 0x20778e then
          (2, .bits 1)
        else (3, .bits 2)
      else if pc.toNat < 0x207794 then
        (3, .bits 0)
      else if pc.toNat < 0x207797 then
        (3, .pure)
      else (5, .bits 1)
    else if pc.toNat < 0x2077a6 then
      if pc.toNat < 0x2077a0 then
        (4, .bits 2)
      else if pc.toNat < 0x2077a3 then
        (3, .bits 0)
      else (3, .pure)
    else if pc.toNat < 0x2077ab then
      (5, .bits 1)
    else if pc.toNat < 0x2077af then
      (4, .bits 2)
    else (3, .bits 0)
  else if pc.toNat < 0x2077c7 then
    if pc.toNat < 0x2077bf then
      if pc.toNat < 0x2077b5 then
        (3, .pure)
      else if pc.toNat < 0x2077bc then
        (7, .bits 1)
      else (3, .bits 1)
    else if pc.toNat < 0x2077c1 then
      (2, .bits 1)
    else if pc.toNat < 0x2077c4 then
      (3, .bits 1)
    else (3, .pure)
  else if pc.toNat < 0x2077cf then
    if pc.toNat < 0x2077c9 then
      (2, .bits 1)
    else if pc.toNat < 0x2077cc then
      (3, .bits 1)
    else (3, .bits 1)
  else if pc.toNat < 0x2077d3 then
    if pc.toNat < 0x2077d2 then
      (3, .bits 1)
    else (1, .load)
  else if pc.toNat < 0x2077d5 then
    (2, .bits 1)
  else (1, .load)

end Kernel.Proofs.Direct.IngressFilter.Timed
